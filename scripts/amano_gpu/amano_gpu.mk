# Build amano_gpu (GPU re-implementation of Amano's make_cert.c) and, with `ref`, Amano's make_cert.c unchanged.
NVCC ?= /usr/local/cuda/bin/nvcc
NVFLAGS = -O3 -std=c++17 -arch=sm_86 -lineinfo -Xptxas -v -Xcompiler -O2,-pthread
AMANO_SRC ?= make_cert.c

all: amano_gpu

amano_gpu: amano_gpu.cu amano_core.h
	$(NVCC) $(NVFLAGS) -o $@ amano_gpu.cu -lpthread 2>&1 | tee ptxas.log

amano_gpu_debug: amano_gpu.cu amano_core.h
	$(NVCC) $(NVFLAGS) -DAMANO_DEBUG -o $@ amano_gpu.cu -lpthread

ref: make_cert

make_cert: $(AMANO_SRC)
	gcc -O2 -o $@ $(AMANO_SRC)

sass: amano_gpu
	/usr/local/cuda/bin/cuobjdump -sass amano_gpu > amano_gpu.sass

clean:
	rm -f amano_gpu amano_gpu_debug make_cert ptxas.log amano_gpu.sass
