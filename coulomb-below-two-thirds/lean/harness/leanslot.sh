#!/usr/bin/env bash
# leanslot.sh COMMAND...: run a Lean command in one of K slots, so that several writers do not exhaust the memory.
# K = LEAN_SLOTS if set, else min(cores, memory / 3 GB), at least 1. Example: leanslot.sh lake build ChaosF.Section7.Proofs.ArrFoo
set -euo pipefail
kb=$(awk '/MemTotal/{print $2}' /proc/meminfo)
for f in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do
  if [ -r "$f" ]; then v=$(cat "$f"); case "$v" in ''|*[!0-9]*) ;; *) [ ${#v} -lt 16 ] && [ $((v/1024)) -lt "$kb" ] && kb=$((v/1024));; esac; fi
done
K=${LEAN_SLOTS:-$(( kb/3000000 < $(nproc) ? kb/3000000 : $(nproc) ))}; [ "$K" -ge 1 ] || K=1
dir="${TMPDIR:-/tmp}/leanslots"; mkdir -p "$dir"
while :; do
  for i in $(seq 1 "$K"); do
    exec 8>"$dir/$i"
    if flock --nonblock 8; then "$@" 8>&-; exit $?; fi
    exec 8>&-
  done
  sleep 2
done
