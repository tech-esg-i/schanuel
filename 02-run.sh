#!/usr/bin/env bash
# Verify the tree in a network-isolated container, then check its evidence on the host.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
image=${SCHANUEL_IMAGE:-schanuel-lean:mathdb}
read -r -a docker_cmd <<< "${SCHANUEL_DOCKER:-sudo docker}"
out=${1:-results}
mkdir -p "$out"
stamp=$(date -u +%Y%m%dT%H%M%SZ)-$$
archive="$out/schanuel-results-$stamp.zip"
log="$out/run-$stamp.log"
part="$archive.part"
target=${SCHANUEL_TARGET:-full}
fresh=${SCHANUEL_FRESH:-1}
replay=${SCHANUEL_RECHECK:-1}
keep=${SCHANUEL_KEEP_GOING:-1}
case "$target" in
  arithmetic|local|logarithms|estimates|measurement|full) ;;
  *) echo "Unknown verification target: $target" >&2; exit 2 ;;
esac
for flag in "$fresh" "$replay" "$keep"; do
  [[ "$flag" == 0 || "$flag" == 1 ]] || { echo "Verification flags must be 0 or 1." >&2; exit 2; }
done
python3 -B tools/verify_results.py --help >/dev/null
sha256sum --quiet -c SHA256SUMS
digest=$(sha256sum SHA256SUMS)
digest=${digest%% *}
identity=$("${docker_cmd[@]}" image inspect --format '{{.Id}} {{index .Config.Labels "org.schanuel.source"}}' "$image")
read -r image_id embedded <<< "$identity"
if [[ -z "$image_id" || "$embedded" != "$digest" ]]; then
  echo "Image does not match these sources. Run bash 01-build.sh first." >&2
  exit 1
fi

extra=()
verify=()
cache=()
if [[ "$keep" == 1 ]]; then extra+=(--keep-going); fi
if [[ "$replay" == 1 && ( "$target" == full || "$target" == arithmetic ) ]]; then
  extra+=(--recheck)
  verify+=(--require-replay)
fi

# A new volume lets a failed full check retain validated upstream objects.
# Never remove a caller-supplied volume. Fresh runs must report zero cache hits.
scratch=''
finish_cache() {
  local status=$?
  if [[ -n "$scratch" ]]; then
    if (( status == 0 )); then
      "${docker_cmd[@]}" volume rm "$scratch" >/dev/null ||
        echo "Could not remove temporary volume $scratch." >&2
    else
      echo "Upstream cache retained in Docker volume $scratch." >&2
      echo "For a cached retry after fixing the failure, run bash verify.sh --resume $scratch" >&2
    fi
  fi
}
if [[ "$fresh" == 1 ]]; then
  verify+=(--require-fresh)
  if [[ "$target" == full ]]; then
    scratch=$("${docker_cmd[@]}" volume create --label org.schanuel.purpose=verification)
    [[ "$scratch" =~ ^[a-f0-9]{64}$ ]] || { echo "Unexpected Docker volume name." >&2; exit 1; }
    trap finish_cache EXIT
    printf '%s\n' "$scratch" > "$out/volume-$stamp.txt"
    cache=(--mount "type=volume,src=$scratch,dst=/cache")
  fi
else
  cache=(--mount "type=volume,src=${SCHANUEL_CACHE:-schanuel-olean},dst=/cache")
fi

echo "Checking $target with image $image_id"
rc=0
"${docker_cmd[@]}" run --rm --platform linux/amd64 --network none \
  --cap-drop ALL --security-opt no-new-privileges "${cache[@]}" \
  "$image_id" "${extra[@]}" --target "$target" --jobs "${SCHANUEL_JOBS:-3}" \
  --threads "${SCHANUEL_THREADS:-2}" --timeout "${SCHANUEL_LEAN_TIMEOUT:-0}" \
  --memory "${SCHANUEL_LEAN_MEMORY:-0}" >"$part" 2> >(tee "$log" >&2) || rc=$?
if [[ -s "$part" ]] && python3 -m zipfile -t "$part" >/dev/null 2>&1; then
  mv "$part" "$archive"
  echo "Results: $archive"
  python3 -B tools/verify_results.py "$archive" --source . --target "$target" "${verify[@]}" || rc=1
else
  echo "No valid results ZIP. See $log" >&2
  rc=1
fi
if (( rc == 0 )); then
  echo "OVERALL RESULT: PASS ($target)"
else
  echo "OVERALL RESULT: FAIL ($target)" >&2
fi
exit "$rc"
