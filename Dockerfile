FROM ubuntu:24.04
ENV DEBIAN_FRONTEND=noninteractive PYTHONDONTWRITEBYTECODE=1
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git tar zstd xz-utils python3 libgmp-dev libstdc++6 \
    && rm -rf /var/lib/apt/lists/*
COPY tools/bootstrap.py tools/Get.lean tools/downloads.sha256 tools/mathlib-modules.txt /tmp/setup/
RUN python3 -B /tmp/setup/bootstrap.py /opt/schanuel && rm -rf /tmp/setup
WORKDIR /work
COPY . /work/
RUN python3 -B tools/runner.py --self-test
ENTRYPOINT ["python3", "-B", "tools/runner.py"]
