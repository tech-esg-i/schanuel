#!/usr/bin/env bash
# Build the compiler image and check the complete source manifest.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
image=${SCHANUEL_IMAGE:-schanuel-lean:mathdb}
read -r -a docker_cmd <<< "${SCHANUEL_DOCKER:-sudo docker}"
mkdir -p results
log="results/build-$(date -u +%Y%m%dT%H%M%SZ)-$$.log"
sha256sum --quiet -c SHA256SUMS
digest=$(sha256sum SHA256SUMS)
digest=${digest%% *}
echo "Building $image (linux/amd64)"
echo "Source manifest SHA-256: $digest"
"${docker_cmd[@]}" build --platform linux/amd64 --progress=plain \
  --label "org.schanuel.source=$digest" --tag "$image" . 2>&1 | tee "$log"
"${docker_cmd[@]}" image inspect --format '{{.Id}} {{.Os}}/{{.Architecture}}' "$image" | tee results/image-id.txt
echo "Build complete."
