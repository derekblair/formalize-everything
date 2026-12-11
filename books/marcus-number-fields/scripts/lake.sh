#!/usr/bin/env bash
# Run Lake for this book with TauCeti's public, anonymous olean cache enabled.
#
# Usage: scripts/lake.sh <lake args...>        e.g. scripts/lake.sh build
#
# Mathlib oleans come from `scripts/lake.sh exe cache get` (Mathlib's own cache).
# TauCeti's own oleans come from TauCeti's public Lake artifact cache
# (https://cache.taucetiproject.org, read anonymously; see TauCeti README "Building"),
# fetched for the exact pinned revision with:
#   scripts/lake.sh cache get --package=TauCeti --service=tauceti-public \
#     --repo=TauCetiProject/TauCeti --rev=23caf7311c77a86c3a20d58a0b596b6da705bd94 --mappings-only
# A cache miss is never fatal: Lake then compiles the needed TauCeti modules from source.
# Nothing is installed; the toolchain is the pinned `lean-toolchain` via elan.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
mkdir -p "$here/.lake"
cfg="$here/.lake/tauceti-cache.toml"
cat > "$cfg" <<'TOML'
cache.defaultService = "tauceti-public"
[[cache.service]]
name = "tauceti-public"
kind = "s3"
artifactEndpoint = "https://cache.taucetiproject.org/artifacts"
revisionEndpoint = "https://cache.taucetiproject.org/revisions"
TOML
export LAKE_CONFIG="$cfg"
export LAKE_CACHE_DIR="$here/.lake/cache"
export PATH="$HOME/.elan/bin:$PATH"
cd "$here"
# Commands that write build outputs are serialized with a lock, so several sessions can share
# one checkout. `lake env lean <file>` (checking a single file) only reads, so it is not locked.
case "${1:-}" in
  build|exe|cache|update|clean|resolve-deps) exec flock "$here/.lake/lake-build.lock" lake "$@" ;;
  *) exec lake "$@" ;;
esac
