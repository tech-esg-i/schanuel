#!/usr/bin/env bash
# Run the full check once, including both traces, replay and evidence validation.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export SCHANUEL_TARGET=full SCHANUEL_KEEP_GOING=1 SCHANUEL_RECHECK=1 SCHANUEL_FRESH=1
if (( $# )); then
  if [[ $# != 2 || "$1" != --resume || ! "${2:-}" =~ ^[a-f0-9]{64}$ ]]; then
    echo "Usage: bash verify.sh [--resume VOLUME_ID]" >&2
    exit 2
  fi
  export SCHANUEL_FRESH=0 SCHANUEL_CACHE="$2"
  read -r -a docker_cmd <<< "${SCHANUEL_DOCKER:-sudo docker}"
  label=$("${docker_cmd[@]}" volume inspect --format '{{index .Labels "org.schanuel.purpose"}}' "$2")
  [[ "$label" == verification ]] || { echo "Not a Schanuel verification volume." >&2; exit 2; }
  echo "Cached run using volume $2"
fi
python3 -B tools/verify_results.py --help >/dev/null
bash 01-build.sh
exec bash 02-run.sh
