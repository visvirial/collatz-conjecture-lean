#!/bin/bash
# al_free_disk.sh: room for the checker 3 oleans on a GitHub runner (used by the assembly jobs of
# .github/workflows/al.yml). The assembly keeps all K oleans and all A oleans until Final (15/31:
# about 9.1 GB + 9.2 GB, 1.9 kB per class) next to the toolchain (3.1 GB), Mathlib (8.0 GB in .lake,
# 0.9 GB in ~/.cache/mathlib) and the generated sources (0.7 GB). / has about 14 GB free, so remove
# software these jobs do not use, and put out/ on the runner's second disk /mnt if it has more room.
df -h / /mnt || true
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /usr/local/.ghcup \
  /usr/share/swift /usr/local/share/boost /opt/hostedtoolcache /usr/local/share/powershell \
  /usr/local/share/chromium /usr/local/lib/node_modules /opt/microsoft /opt/google || true
sudo docker image prune -af > /dev/null 2>&1 || true
ra=$(df -Pk / | awk 'NR==2 {print $4}')
if [ -d /mnt ] && [ "$(stat -c %d /mnt)" != "$(stat -c %d /)" ] && \
   [ "$(df -Pk /mnt | awk 'NR==2 {print $4}')" -gt "$ra" ]; then
  sudo mkdir -p /mnt/al && sudo chown "$(id -u):$(id -g)" /mnt/al
  ln -s /mnt/al out
  echo "out -> /mnt/al"
fi
df -h / /mnt || true
