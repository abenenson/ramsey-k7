import RamseySeven.OrderEight.Coverage.PairCheck

namespace Comparison.Cover
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem w0 : Span pairTest 0 32 :=
  Span.check (by decide +kernel)

private theorem w32 : Span pairTest 32 64 :=
  Span.check (by decide +kernel)

private theorem w64 : Span pairTest 64 96 :=
  Span.check (by decide +kernel)

private theorem w96 : Span pairTest 96 128 :=
  Span.check (by decide +kernel)

private theorem w128 : Span pairTest 128 160 :=
  Span.check (by decide +kernel)

private theorem w160 : Span pairTest 160 192 :=
  Span.check (by decide +kernel)

private theorem w192 : Span pairTest 192 224 :=
  Span.check (by decide +kernel)

private theorem w224 : Span pairTest 224 256 :=
  Span.check (by decide +kernel)

private theorem w256 : Span pairTest 256 288 :=
  Span.check (by decide +kernel)

private theorem w288 : Span pairTest 288 320 :=
  Span.check (by decide +kernel)

private theorem w320 : Span pairTest 320 352 :=
  Span.check (by decide +kernel)

private theorem w352 : Span pairTest 352 384 :=
  Span.check (by decide +kernel)

private theorem w384 : Span pairTest 384 416 :=
  Span.check (by decide +kernel)

private theorem w416 : Span pairTest 416 448 :=
  Span.check (by decide +kernel)

private theorem w448 : Span pairTest 448 480 :=
  Span.check (by decide +kernel)

private theorem w480 : Span pairTest 480 512 :=
  Span.check (by decide +kernel)

private theorem w512 : Span pairTest 512 544 :=
  Span.check (by decide +kernel)

private theorem w544 : Span pairTest 544 576 :=
  Span.check (by decide +kernel)

private theorem w576 : Span pairTest 576 608 :=
  Span.check (by decide +kernel)

private theorem w608 : Span pairTest 608 640 :=
  Span.check (by decide +kernel)

private theorem w640 : Span pairTest 640 672 :=
  Span.check (by decide +kernel)

private theorem w672 : Span pairTest 672 704 :=
  Span.check (by decide +kernel)

private theorem w704 : Span pairTest 704 736 :=
  Span.check (by decide +kernel)

private theorem w736 : Span pairTest 736 768 :=
  Span.check (by decide +kernel)

private theorem w768 : Span pairTest 768 800 :=
  Span.check (by decide +kernel)

private theorem w800 : Span pairTest 800 832 :=
  Span.check (by decide +kernel)

private theorem w832 : Span pairTest 832 864 :=
  Span.check (by decide +kernel)

private theorem w864 : Span pairTest 864 896 :=
  Span.check (by decide +kernel)

private theorem w896 : Span pairTest 896 928 :=
  Span.check (by decide +kernel)

private theorem w928 : Span pairTest 928 960 :=
  Span.check (by decide +kernel)

private theorem w960 : Span pairTest 960 992 :=
  Span.check (by decide +kernel)

private theorem w992 : Span pairTest 992 1024 :=
  Span.check (by decide +kernel)

private theorem w1024 : Span pairTest 1024 1056 :=
  Span.check (by decide +kernel)

private theorem w1056 : Span pairTest 1056 1088 :=
  Span.check (by decide +kernel)

private theorem w1088 : Span pairTest 1088 1120 :=
  Span.check (by decide +kernel)

private theorem w1120 : Span pairTest 1120 1152 :=
  Span.check (by decide +kernel)

private theorem w1152 : Span pairTest 1152 1184 :=
  Span.check (by decide +kernel)

private theorem w1184 : Span pairTest 1184 1216 :=
  Span.check (by decide +kernel)

private theorem w1216 : Span pairTest 1216 1248 :=
  Span.check (by decide +kernel)

private theorem w1248 : Span pairTest 1248 1280 :=
  Span.check (by decide +kernel)

private theorem w1280 : Span pairTest 1280 1312 :=
  Span.check (by decide +kernel)

private theorem w1312 : Span pairTest 1312 1344 :=
  Span.check (by decide +kernel)

private theorem w1344 : Span pairTest 1344 1376 :=
  Span.check (by decide +kernel)

private theorem w1376 : Span pairTest 1376 1408 :=
  Span.check (by decide +kernel)

private theorem w1408 : Span pairTest 1408 1440 :=
  Span.check (by decide +kernel)

private theorem w1440 : Span pairTest 1440 1472 :=
  Span.check (by decide +kernel)

private theorem w1472 : Span pairTest 1472 1504 :=
  Span.check (by decide +kernel)

private theorem w1504 : Span pairTest 1504 1536 :=
  Span.check (by decide +kernel)

private theorem w1536 : Span pairTest 1536 1568 :=
  Span.check (by decide +kernel)

private theorem w1568 : Span pairTest 1568 1600 :=
  Span.check (by decide +kernel)

private theorem w1600 : Span pairTest 1600 1632 :=
  Span.check (by decide +kernel)

private theorem w1632 : Span pairTest 1632 1664 :=
  Span.check (by decide +kernel)

private theorem w1664 : Span pairTest 1664 1696 :=
  Span.check (by decide +kernel)

private theorem w1696 : Span pairTest 1696 1728 :=
  Span.check (by decide +kernel)

private theorem w1728 : Span pairTest 1728 1760 :=
  Span.check (by decide +kernel)

private theorem w1760 : Span pairTest 1760 1792 :=
  Span.check (by decide +kernel)

private theorem w1792 : Span pairTest 1792 1824 :=
  Span.check (by decide +kernel)

private theorem w1824 : Span pairTest 1824 1856 :=
  Span.check (by decide +kernel)

private theorem w1856 : Span pairTest 1856 1888 :=
  Span.check (by decide +kernel)

private theorem w1888 : Span pairTest 1888 1920 :=
  Span.check (by decide +kernel)

private theorem w1920 : Span pairTest 1920 1952 :=
  Span.check (by decide +kernel)

private theorem w1952 : Span pairTest 1952 1984 :=
  Span.check (by decide +kernel)

private theorem w1984 : Span pairTest 1984 2016 :=
  Span.check (by decide +kernel)

private theorem w2016 : Span pairTest 2016 2048 :=
  Span.check (by decide +kernel)

private theorem w2048 : Span pairTest 2048 2080 :=
  Span.check (by decide +kernel)

private theorem w2080 : Span pairTest 2080 2112 :=
  Span.check (by decide +kernel)

private theorem w2112 : Span pairTest 2112 2144 :=
  Span.check (by decide +kernel)

private theorem w2144 : Span pairTest 2144 2176 :=
  Span.check (by decide +kernel)

private theorem w2176 : Span pairTest 2176 2208 :=
  Span.check (by decide +kernel)

private theorem w2208 : Span pairTest 2208 2240 :=
  Span.check (by decide +kernel)

private theorem w2240 : Span pairTest 2240 2272 :=
  Span.check (by decide +kernel)

private theorem w2272 : Span pairTest 2272 2304 :=
  Span.check (by decide +kernel)

private theorem w2304 : Span pairTest 2304 2336 :=
  Span.check (by decide +kernel)

private theorem w2336 : Span pairTest 2336 2368 :=
  Span.check (by decide +kernel)

private theorem w2368 : Span pairTest 2368 2400 :=
  Span.check (by decide +kernel)

private theorem w2400 : Span pairTest 2400 2432 :=
  Span.check (by decide +kernel)

private theorem w2432 : Span pairTest 2432 2464 :=
  Span.check (by decide +kernel)

private theorem w2464 : Span pairTest 2464 2496 :=
  Span.check (by decide +kernel)

private theorem w2496 : Span pairTest 2496 2528 :=
  Span.check (by decide +kernel)

private theorem w2528 : Span pairTest 2528 2560 :=
  Span.check (by decide +kernel)

private theorem w2560 : Span pairTest 2560 2592 :=
  Span.check (by decide +kernel)

private theorem w2592 : Span pairTest 2592 2624 :=
  Span.check (by decide +kernel)

private theorem w2624 : Span pairTest 2624 2656 :=
  Span.check (by decide +kernel)

private theorem w2656 : Span pairTest 2656 2688 :=
  Span.check (by decide +kernel)

private theorem w2688 : Span pairTest 2688 2720 :=
  Span.check (by decide +kernel)

private theorem w2720 : Span pairTest 2720 2752 :=
  Span.check (by decide +kernel)

private theorem w2752 : Span pairTest 2752 2784 :=
  Span.check (by decide +kernel)

private theorem w2784 : Span pairTest 2784 2816 :=
  Span.check (by decide +kernel)

private theorem w2816 : Span pairTest 2816 2848 :=
  Span.check (by decide +kernel)

private theorem w2848 : Span pairTest 2848 2880 :=
  Span.check (by decide +kernel)

private theorem w2880 : Span pairTest 2880 2912 :=
  Span.check (by decide +kernel)

private theorem w2912 : Span pairTest 2912 2944 :=
  Span.check (by decide +kernel)

private theorem w2944 : Span pairTest 2944 2976 :=
  Span.check (by decide +kernel)

private theorem w2976 : Span pairTest 2976 3008 :=
  Span.check (by decide +kernel)

private theorem w3008 : Span pairTest 3008 3040 :=
  Span.check (by decide +kernel)

private theorem w3040 : Span pairTest 3040 3072 :=
  Span.check (by decide +kernel)

private theorem w3072 : Span pairTest 3072 3104 :=
  Span.check (by decide +kernel)

private theorem w3104 : Span pairTest 3104 3136 :=
  Span.check (by decide +kernel)

private theorem w3136 : Span pairTest 3136 3168 :=
  Span.check (by decide +kernel)

private theorem w3168 : Span pairTest 3168 3200 :=
  Span.check (by decide +kernel)

private theorem w3200 : Span pairTest 3200 3232 :=
  Span.check (by decide +kernel)

private theorem w3232 : Span pairTest 3232 3264 :=
  Span.check (by decide +kernel)

private theorem w3264 : Span pairTest 3264 3296 :=
  Span.check (by decide +kernel)

private theorem w3296 : Span pairTest 3296 3328 :=
  Span.check (by decide +kernel)

private theorem w3328 : Span pairTest 3328 3360 :=
  Span.check (by decide +kernel)

private theorem w3360 : Span pairTest 3360 3392 :=
  Span.check (by decide +kernel)

private theorem w3392 : Span pairTest 3392 3424 :=
  Span.check (by decide +kernel)

private theorem w3424 : Span pairTest 3424 3456 :=
  Span.check (by decide +kernel)

private theorem w3456 : Span pairTest 3456 3488 :=
  Span.check (by decide +kernel)

private theorem w3488 : Span pairTest 3488 3520 :=
  Span.check (by decide +kernel)

private theorem w3520 : Span pairTest 3520 3552 :=
  Span.check (by decide +kernel)

private theorem w3552 : Span pairTest 3552 3584 :=
  Span.check (by decide +kernel)

private theorem w3584 : Span pairTest 3584 3616 :=
  Span.check (by decide +kernel)

private theorem w3616 : Span pairTest 3616 3648 :=
  Span.check (by decide +kernel)

private theorem w3648 : Span pairTest 3648 3680 :=
  Span.check (by decide +kernel)

private theorem w3680 : Span pairTest 3680 3712 :=
  Span.check (by decide +kernel)

private theorem w3712 : Span pairTest 3712 3744 :=
  Span.check (by decide +kernel)

private theorem w3744 : Span pairTest 3744 3776 :=
  Span.check (by decide +kernel)

private theorem w3776 : Span pairTest 3776 3808 :=
  Span.check (by decide +kernel)

private theorem w3808 : Span pairTest 3808 3840 :=
  Span.check (by decide +kernel)

private theorem w3840 : Span pairTest 3840 3872 :=
  Span.check (by decide +kernel)

private theorem w3872 : Span pairTest 3872 3904 :=
  Span.check (by decide +kernel)

private theorem w3904 : Span pairTest 3904 3936 :=
  Span.check (by decide +kernel)

private theorem w3936 : Span pairTest 3936 3968 :=
  Span.check (by decide +kernel)

private theorem w3968 : Span pairTest 3968 4000 :=
  Span.check (by decide +kernel)

private theorem w4000 : Span pairTest 4000 4032 :=
  Span.check (by decide +kernel)

private theorem w4032 : Span pairTest 4032 4064 :=
  Span.check (by decide +kernel)

private theorem w4064 : Span pairTest 4064 4096 :=
  Span.check (by decide +kernel)

private theorem w4096 : Span pairTest 4096 4128 :=
  Span.check (by decide +kernel)

private theorem w4128 : Span pairTest 4128 4160 :=
  Span.check (by decide +kernel)

private theorem w4160 : Span pairTest 4160 4192 :=
  Span.check (by decide +kernel)

private theorem w4192 : Span pairTest 4192 4224 :=
  Span.check (by decide +kernel)

private theorem w4224 : Span pairTest 4224 4256 :=
  Span.check (by decide +kernel)

private theorem w4256 : Span pairTest 4256 4288 :=
  Span.check (by decide +kernel)

private theorem w4288 : Span pairTest 4288 4320 :=
  Span.check (by decide +kernel)

private theorem w4320 : Span pairTest 4320 4352 :=
  Span.check (by decide +kernel)

private theorem w4352 : Span pairTest 4352 4384 :=
  Span.check (by decide +kernel)

private theorem w4384 : Span pairTest 4384 4416 :=
  Span.check (by decide +kernel)

private theorem w4416 : Span pairTest 4416 4448 :=
  Span.check (by decide +kernel)

private theorem w4448 : Span pairTest 4448 4480 :=
  Span.check (by decide +kernel)

private theorem w4480 : Span pairTest 4480 4512 :=
  Span.check (by decide +kernel)

private theorem w4512 : Span pairTest 4512 4544 :=
  Span.check (by decide +kernel)

private theorem w4544 : Span pairTest 4544 4576 :=
  Span.check (by decide +kernel)

private theorem w4576 : Span pairTest 4576 4608 :=
  Span.check (by decide +kernel)

private theorem w4608 : Span pairTest 4608 4640 :=
  Span.check (by decide +kernel)

private theorem w4640 : Span pairTest 4640 4672 :=
  Span.check (by decide +kernel)

private theorem w4672 : Span pairTest 4672 4704 :=
  Span.check (by decide +kernel)

private theorem w4704 : Span pairTest 4704 4736 :=
  Span.check (by decide +kernel)

private theorem w4736 : Span pairTest 4736 4768 :=
  Span.check (by decide +kernel)

private theorem w4768 : Span pairTest 4768 4800 :=
  Span.check (by decide +kernel)

private theorem w4800 : Span pairTest 4800 4832 :=
  Span.check (by decide +kernel)

private theorem w4832 : Span pairTest 4832 4864 :=
  Span.check (by decide +kernel)

private theorem w4864 : Span pairTest 4864 4896 :=
  Span.check (by decide +kernel)

private theorem w4896 : Span pairTest 4896 4928 :=
  Span.check (by decide +kernel)

private theorem w4928 : Span pairTest 4928 4960 :=
  Span.check (by decide +kernel)

private theorem w4960 : Span pairTest 4960 4992 :=
  Span.check (by decide +kernel)

private theorem w4992 : Span pairTest 4992 5024 :=
  Span.check (by decide +kernel)

private theorem w5024 : Span pairTest 5024 5056 :=
  Span.check (by decide +kernel)

private theorem w5056 : Span pairTest 5056 5088 :=
  Span.check (by decide +kernel)

private theorem w5088 : Span pairTest 5088 5120 :=
  Span.check (by decide +kernel)

private theorem w5120 : Span pairTest 5120 5152 :=
  Span.check (by decide +kernel)

private theorem w5152 : Span pairTest 5152 5184 :=
  Span.check (by decide +kernel)

private theorem w5184 : Span pairTest 5184 5216 :=
  Span.check (by decide +kernel)

private theorem w5216 : Span pairTest 5216 5248 :=
  Span.check (by decide +kernel)

private theorem w5248 : Span pairTest 5248 5280 :=
  Span.check (by decide +kernel)

private theorem w5280 : Span pairTest 5280 5312 :=
  Span.check (by decide +kernel)

private theorem w5312 : Span pairTest 5312 5344 :=
  Span.check (by decide +kernel)

private theorem w5344 : Span pairTest 5344 5376 :=
  Span.check (by decide +kernel)

private theorem w5376 : Span pairTest 5376 5408 :=
  Span.check (by decide +kernel)

private theorem w5408 : Span pairTest 5408 5440 :=
  Span.check (by decide +kernel)

private theorem w5440 : Span pairTest 5440 5472 :=
  Span.check (by decide +kernel)

private theorem w5472 : Span pairTest 5472 5504 :=
  Span.check (by decide +kernel)

private theorem w5504 : Span pairTest 5504 5536 :=
  Span.check (by decide +kernel)

private theorem w5536 : Span pairTest 5536 5568 :=
  Span.check (by decide +kernel)

private theorem w5568 : Span pairTest 5568 5600 :=
  Span.check (by decide +kernel)

private theorem w5600 : Span pairTest 5600 5632 :=
  Span.check (by decide +kernel)

private theorem w5632 : Span pairTest 5632 5664 :=
  Span.check (by decide +kernel)

private theorem w5664 : Span pairTest 5664 5696 :=
  Span.check (by decide +kernel)

private theorem w5696 : Span pairTest 5696 5728 :=
  Span.check (by decide +kernel)

private theorem w5728 : Span pairTest 5728 5760 :=
  Span.check (by decide +kernel)

private theorem w5760 : Span pairTest 5760 5792 :=
  Span.check (by decide +kernel)

private theorem w5792 : Span pairTest 5792 5824 :=
  Span.check (by decide +kernel)

private theorem w5824 : Span pairTest 5824 5856 :=
  Span.check (by decide +kernel)

private theorem w5856 : Span pairTest 5856 5888 :=
  Span.check (by decide +kernel)

private theorem w5888 : Span pairTest 5888 5920 :=
  Span.check (by decide +kernel)

private theorem w5920 : Span pairTest 5920 5952 :=
  Span.check (by decide +kernel)

private theorem w5952 : Span pairTest 5952 5984 :=
  Span.check (by decide +kernel)

private theorem w5984 : Span pairTest 5984 6016 :=
  Span.check (by decide +kernel)

private theorem w6016 : Span pairTest 6016 6048 :=
  Span.check (by decide +kernel)

private theorem w6048 : Span pairTest 6048 6080 :=
  Span.check (by decide +kernel)

private theorem w6080 : Span pairTest 6080 6112 :=
  Span.check (by decide +kernel)

private theorem w6112 : Span pairTest 6112 6144 :=
  Span.check (by decide +kernel)

private theorem w6144 : Span pairTest 6144 6176 :=
  Span.check (by decide +kernel)

private theorem w6176 : Span pairTest 6176 6208 :=
  Span.check (by decide +kernel)

private theorem w6208 : Span pairTest 6208 6240 :=
  Span.check (by decide +kernel)

private theorem w6240 : Span pairTest 6240 6272 :=
  Span.check (by decide +kernel)

private theorem w6272 : Span pairTest 6272 6304 :=
  Span.check (by decide +kernel)

private theorem w6304 : Span pairTest 6304 6336 :=
  Span.check (by decide +kernel)

private theorem w6336 : Span pairTest 6336 6368 :=
  Span.check (by decide +kernel)

private theorem w6368 : Span pairTest 6368 6400 :=
  Span.check (by decide +kernel)

private theorem w6400 : Span pairTest 6400 6432 :=
  Span.check (by decide +kernel)

private theorem w6432 : Span pairTest 6432 6464 :=
  Span.check (by decide +kernel)

private theorem w6464 : Span pairTest 6464 6496 :=
  Span.check (by decide +kernel)

private theorem w6496 : Span pairTest 6496 6528 :=
  Span.check (by decide +kernel)

private theorem w6528 : Span pairTest 6528 6560 :=
  Span.check (by decide +kernel)

private theorem w6560 : Span pairTest 6560 6592 :=
  Span.check (by decide +kernel)

private theorem w6592 : Span pairTest 6592 6624 :=
  Span.check (by decide +kernel)

private theorem w6624 : Span pairTest 6624 6656 :=
  Span.check (by decide +kernel)

private theorem w6656 : Span pairTest 6656 6688 :=
  Span.check (by decide +kernel)

private theorem w6688 : Span pairTest 6688 6720 :=
  Span.check (by decide +kernel)

private theorem w6720 : Span pairTest 6720 6752 :=
  Span.check (by decide +kernel)

private theorem w6752 : Span pairTest 6752 6784 :=
  Span.check (by decide +kernel)

private theorem w6784 : Span pairTest 6784 6816 :=
  Span.check (by decide +kernel)

private theorem w6816 : Span pairTest 6816 6848 :=
  Span.check (by decide +kernel)

private theorem w6848 : Span pairTest 6848 6880 :=
  Span.check (by decide +kernel)

private theorem w6880 : Span pairTest 6880 6912 :=
  Span.check (by decide +kernel)

private theorem w6912 : Span pairTest 6912 6944 :=
  Span.check (by decide +kernel)

private theorem w6944 : Span pairTest 6944 6976 :=
  Span.check (by decide +kernel)

private theorem w6976 : Span pairTest 6976 7008 :=
  Span.check (by decide +kernel)

private theorem w7008 : Span pairTest 7008 7040 :=
  Span.check (by decide +kernel)

private theorem w7040 : Span pairTest 7040 7072 :=
  Span.check (by decide +kernel)

private theorem w7072 : Span pairTest 7072 7104 :=
  Span.check (by decide +kernel)

private theorem w7104 : Span pairTest 7104 7136 :=
  Span.check (by decide +kernel)

private theorem w7136 : Span pairTest 7136 7168 :=
  Span.check (by decide +kernel)

private theorem w7168 : Span pairTest 7168 7200 :=
  Span.check (by decide +kernel)

private theorem w7200 : Span pairTest 7200 7232 :=
  Span.check (by decide +kernel)

private theorem w7232 : Span pairTest 7232 7264 :=
  Span.check (by decide +kernel)

private theorem w7264 : Span pairTest 7264 7296 :=
  Span.check (by decide +kernel)

private theorem w7296 : Span pairTest 7296 7328 :=
  Span.check (by decide +kernel)

private theorem w7328 : Span pairTest 7328 7360 :=
  Span.check (by decide +kernel)

private theorem w7360 : Span pairTest 7360 7392 :=
  Span.check (by decide +kernel)

private theorem w7392 : Span pairTest 7392 7424 :=
  Span.check (by decide +kernel)

private theorem w7424 : Span pairTest 7424 7456 :=
  Span.check (by decide +kernel)

private theorem w7456 : Span pairTest 7456 7488 :=
  Span.check (by decide +kernel)

private theorem w7488 : Span pairTest 7488 7520 :=
  Span.check (by decide +kernel)

private theorem w7520 : Span pairTest 7520 7552 :=
  Span.check (by decide +kernel)

private theorem w7552 : Span pairTest 7552 7584 :=
  Span.check (by decide +kernel)

private theorem w7584 : Span pairTest 7584 7616 :=
  Span.check (by decide +kernel)

private theorem w7616 : Span pairTest 7616 7648 :=
  Span.check (by decide +kernel)

private theorem w7648 : Span pairTest 7648 7680 :=
  Span.check (by decide +kernel)

private theorem w7680 : Span pairTest 7680 7712 :=
  Span.check (by decide +kernel)

private theorem w7712 : Span pairTest 7712 7744 :=
  Span.check (by decide +kernel)

private theorem w7744 : Span pairTest 7744 7776 :=
  Span.check (by decide +kernel)

private theorem w7776 : Span pairTest 7776 7808 :=
  Span.check (by decide +kernel)

private theorem w7808 : Span pairTest 7808 7840 :=
  Span.check (by decide +kernel)

private theorem w7840 : Span pairTest 7840 7872 :=
  Span.check (by decide +kernel)

private theorem w7872 : Span pairTest 7872 7904 :=
  Span.check (by decide +kernel)

private theorem w7904 : Span pairTest 7904 7936 :=
  Span.check (by decide +kernel)

private theorem w7936 : Span pairTest 7936 7968 :=
  Span.check (by decide +kernel)

private theorem w7968 : Span pairTest 7968 8000 :=
  Span.check (by decide +kernel)

private theorem w8000 : Span pairTest 8000 8032 :=
  Span.check (by decide +kernel)

private theorem w8032 : Span pairTest 8032 8064 :=
  Span.check (by decide +kernel)

private theorem w8064 : Span pairTest 8064 8096 :=
  Span.check (by decide +kernel)

private theorem w8096 : Span pairTest 8096 8128 :=
  Span.check (by decide +kernel)

private theorem w8128 : Span pairTest 8128 8160 :=
  Span.check (by decide +kernel)

private theorem w8160 : Span pairTest 8160 8192 :=
  Span.check (by decide +kernel)

private theorem w8192 : Span pairTest 8192 8224 :=
  Span.check (by decide +kernel)

private theorem w8224 : Span pairTest 8224 8256 :=
  Span.check (by decide +kernel)

private theorem w8256 : Span pairTest 8256 8288 :=
  Span.check (by decide +kernel)

private theorem w8288 : Span pairTest 8288 8320 :=
  Span.check (by decide +kernel)

private theorem w8320 : Span pairTest 8320 8352 :=
  Span.check (by decide +kernel)

private theorem w8352 : Span pairTest 8352 8384 :=
  Span.check (by decide +kernel)

private theorem w8384 : Span pairTest 8384 8416 :=
  Span.check (by decide +kernel)

private theorem w8416 : Span pairTest 8416 8448 :=
  Span.check (by decide +kernel)

private theorem w8448 : Span pairTest 8448 8480 :=
  Span.check (by decide +kernel)

private theorem w8480 : Span pairTest 8480 8512 :=
  Span.check (by decide +kernel)

private theorem w8512 : Span pairTest 8512 8544 :=
  Span.check (by decide +kernel)

private theorem w8544 : Span pairTest 8544 8576 :=
  Span.check (by decide +kernel)

private theorem w8576 : Span pairTest 8576 8608 :=
  Span.check (by decide +kernel)

private theorem w8608 : Span pairTest 8608 8640 :=
  Span.check (by decide +kernel)

private theorem w8640 : Span pairTest 8640 8672 :=
  Span.check (by decide +kernel)

private theorem w8672 : Span pairTest 8672 8704 :=
  Span.check (by decide +kernel)

private theorem w8704 : Span pairTest 8704 8736 :=
  Span.check (by decide +kernel)

private theorem w8736 : Span pairTest 8736 8768 :=
  Span.check (by decide +kernel)

private theorem w8768 : Span pairTest 8768 8800 :=
  Span.check (by decide +kernel)

private theorem w8800 : Span pairTest 8800 8832 :=
  Span.check (by decide +kernel)

private theorem w8832 : Span pairTest 8832 8864 :=
  Span.check (by decide +kernel)

private theorem w8864 : Span pairTest 8864 8896 :=
  Span.check (by decide +kernel)

private theorem w8896 : Span pairTest 8896 8928 :=
  Span.check (by decide +kernel)

private theorem w8928 : Span pairTest 8928 8960 :=
  Span.check (by decide +kernel)

private theorem w8960 : Span pairTest 8960 8992 :=
  Span.check (by decide +kernel)

private theorem w8992 : Span pairTest 8992 9024 :=
  Span.check (by decide +kernel)

private theorem w9024 : Span pairTest 9024 9056 :=
  Span.check (by decide +kernel)

private theorem w9056 : Span pairTest 9056 9088 :=
  Span.check (by decide +kernel)

private theorem w9088 : Span pairTest 9088 9120 :=
  Span.check (by decide +kernel)

private theorem w9120 : Span pairTest 9120 9152 :=
  Span.check (by decide +kernel)

private theorem w9152 : Span pairTest 9152 9184 :=
  Span.check (by decide +kernel)

private theorem w9184 : Span pairTest 9184 9216 :=
  Span.check (by decide +kernel)

private theorem w9216 : Span pairTest 9216 9248 :=
  Span.check (by decide +kernel)

private theorem w9248 : Span pairTest 9248 9280 :=
  Span.check (by decide +kernel)

private theorem w9280 : Span pairTest 9280 9312 :=
  Span.check (by decide +kernel)

private theorem w9312 : Span pairTest 9312 9344 :=
  Span.check (by decide +kernel)

private theorem w9344 : Span pairTest 9344 9376 :=
  Span.check (by decide +kernel)

private theorem w9376 : Span pairTest 9376 9408 :=
  Span.check (by decide +kernel)

private theorem w9408 : Span pairTest 9408 9440 :=
  Span.check (by decide +kernel)

private theorem w9440 : Span pairTest 9440 9472 :=
  Span.check (by decide +kernel)

private theorem w9472 : Span pairTest 9472 9504 :=
  Span.check (by decide +kernel)

private theorem w9504 : Span pairTest 9504 9536 :=
  Span.check (by decide +kernel)

private theorem w9536 : Span pairTest 9536 9568 :=
  Span.check (by decide +kernel)

private theorem w9568 : Span pairTest 9568 9600 :=
  Span.check (by decide +kernel)

private theorem w9600 : Span pairTest 9600 9632 :=
  Span.check (by decide +kernel)

private theorem w9632 : Span pairTest 9632 9664 :=
  Span.check (by decide +kernel)

private theorem w9664 : Span pairTest 9664 9696 :=
  Span.check (by decide +kernel)

private theorem w9696 : Span pairTest 9696 9728 :=
  Span.check (by decide +kernel)

private theorem w9728 : Span pairTest 9728 9760 :=
  Span.check (by decide +kernel)

private theorem w9760 : Span pairTest 9760 9792 :=
  Span.check (by decide +kernel)

private theorem w9792 : Span pairTest 9792 9824 :=
  Span.check (by decide +kernel)

private theorem w9824 : Span pairTest 9824 9856 :=
  Span.check (by decide +kernel)

private theorem w9856 : Span pairTest 9856 9888 :=
  Span.check (by decide +kernel)

private theorem w9888 : Span pairTest 9888 9920 :=
  Span.check (by decide +kernel)

private theorem w9920 : Span pairTest 9920 9952 :=
  Span.check (by decide +kernel)

private theorem w9952 : Span pairTest 9952 9984 :=
  Span.check (by decide +kernel)

private theorem w9984 : Span pairTest 9984 10016 :=
  Span.check (by decide +kernel)

private theorem w10016 : Span pairTest 10016 10048 :=
  Span.check (by decide +kernel)

private theorem w10048 : Span pairTest 10048 10080 :=
  Span.check (by decide +kernel)

private theorem w10080 : Span pairTest 10080 10112 :=
  Span.check (by decide +kernel)

private theorem w10112 : Span pairTest 10112 10144 :=
  Span.check (by decide +kernel)

private theorem w10144 : Span pairTest 10144 10176 :=
  Span.check (by decide +kernel)

private theorem w10176 : Span pairTest 10176 10208 :=
  Span.check (by decide +kernel)

private theorem w10208 : Span pairTest 10208 10240 :=
  Span.check (by decide +kernel)

private theorem w10240 : Span pairTest 10240 10272 :=
  Span.check (by decide +kernel)

private theorem w10272 : Span pairTest 10272 10304 :=
  Span.check (by decide +kernel)

private theorem w10304 : Span pairTest 10304 10336 :=
  Span.check (by decide +kernel)

private theorem w10336 : Span pairTest 10336 10368 :=
  Span.check (by decide +kernel)

private theorem w10368 : Span pairTest 10368 10400 :=
  Span.check (by decide +kernel)

private theorem w10400 : Span pairTest 10400 10432 :=
  Span.check (by decide +kernel)

private theorem w10432 : Span pairTest 10432 10464 :=
  Span.check (by decide +kernel)

private theorem w10464 : Span pairTest 10464 10496 :=
  Span.check (by decide +kernel)

private theorem w10496 : Span pairTest 10496 10528 :=
  Span.check (by decide +kernel)

private theorem w10528 : Span pairTest 10528 10560 :=
  Span.check (by decide +kernel)

private theorem w10560 : Span pairTest 10560 10592 :=
  Span.check (by decide +kernel)

private theorem w10592 : Span pairTest 10592 10624 :=
  Span.check (by decide +kernel)

private theorem w10624 : Span pairTest 10624 10656 :=
  Span.check (by decide +kernel)

private theorem w10656 : Span pairTest 10656 10688 :=
  Span.check (by decide +kernel)

private theorem w10688 : Span pairTest 10688 10720 :=
  Span.check (by decide +kernel)

private theorem w10720 : Span pairTest 10720 10752 :=
  Span.check (by decide +kernel)

private theorem w10752 : Span pairTest 10752 10784 :=
  Span.check (by decide +kernel)

private theorem w10784 : Span pairTest 10784 10816 :=
  Span.check (by decide +kernel)

private theorem w10816 : Span pairTest 10816 10848 :=
  Span.check (by decide +kernel)

private theorem w10848 : Span pairTest 10848 10880 :=
  Span.check (by decide +kernel)

private theorem w10880 : Span pairTest 10880 10912 :=
  Span.check (by decide +kernel)

private theorem w10912 : Span pairTest 10912 10944 :=
  Span.check (by decide +kernel)

private theorem w10944 : Span pairTest 10944 10976 :=
  Span.check (by decide +kernel)

private theorem w10976 : Span pairTest 10976 11008 :=
  Span.check (by decide +kernel)

private theorem w11008 : Span pairTest 11008 11040 :=
  Span.check (by decide +kernel)

private theorem w11040 : Span pairTest 11040 11072 :=
  Span.check (by decide +kernel)

private theorem w11072 : Span pairTest 11072 11104 :=
  Span.check (by decide +kernel)

private theorem w11104 : Span pairTest 11104 11136 :=
  Span.check (by decide +kernel)

private theorem w11136 : Span pairTest 11136 11168 :=
  Span.check (by decide +kernel)

private theorem w11168 : Span pairTest 11168 11200 :=
  Span.check (by decide +kernel)

private theorem w11200 : Span pairTest 11200 11232 :=
  Span.check (by decide +kernel)

private theorem w11232 : Span pairTest 11232 11264 :=
  Span.check (by decide +kernel)

private theorem w11264 : Span pairTest 11264 11296 :=
  Span.check (by decide +kernel)

private theorem w11296 : Span pairTest 11296 11328 :=
  Span.check (by decide +kernel)

private theorem w11328 : Span pairTest 11328 11360 :=
  Span.check (by decide +kernel)

private theorem w11360 : Span pairTest 11360 11392 :=
  Span.check (by decide +kernel)

private theorem w11392 : Span pairTest 11392 11424 :=
  Span.check (by decide +kernel)

private theorem w11424 : Span pairTest 11424 11456 :=
  Span.check (by decide +kernel)

private theorem w11456 : Span pairTest 11456 11488 :=
  Span.check (by decide +kernel)

private theorem w11488 : Span pairTest 11488 11520 :=
  Span.check (by decide +kernel)

private theorem w11520 : Span pairTest 11520 11552 :=
  Span.check (by decide +kernel)

private theorem w11552 : Span pairTest 11552 11584 :=
  Span.check (by decide +kernel)

private theorem w11584 : Span pairTest 11584 11616 :=
  Span.check (by decide +kernel)

private theorem w11616 : Span pairTest 11616 11648 :=
  Span.check (by decide +kernel)

private theorem w11648 : Span pairTest 11648 11680 :=
  Span.check (by decide +kernel)

private theorem w11680 : Span pairTest 11680 11712 :=
  Span.check (by decide +kernel)

private theorem w11712 : Span pairTest 11712 11744 :=
  Span.check (by decide +kernel)

private theorem w11744 : Span pairTest 11744 11776 :=
  Span.check (by decide +kernel)

private theorem w11776 : Span pairTest 11776 11808 :=
  Span.check (by decide +kernel)

private theorem w11808 : Span pairTest 11808 11840 :=
  Span.check (by decide +kernel)

private theorem w11840 : Span pairTest 11840 11872 :=
  Span.check (by decide +kernel)

private theorem w11872 : Span pairTest 11872 11904 :=
  Span.check (by decide +kernel)

private theorem w11904 : Span pairTest 11904 11936 :=
  Span.check (by decide +kernel)

private theorem w11936 : Span pairTest 11936 11968 :=
  Span.check (by decide +kernel)

private theorem w11968 : Span pairTest 11968 12000 :=
  Span.check (by decide +kernel)

private theorem w12000 : Span pairTest 12000 12032 :=
  Span.check (by decide +kernel)

private theorem w12032 : Span pairTest 12032 12064 :=
  Span.check (by decide +kernel)

private theorem w12064 : Span pairTest 12064 12096 :=
  Span.check (by decide +kernel)

private theorem w12096 : Span pairTest 12096 12128 :=
  Span.check (by decide +kernel)

private theorem w12128 : Span pairTest 12128 12160 :=
  Span.check (by decide +kernel)

private theorem w12160 : Span pairTest 12160 12192 :=
  Span.check (by decide +kernel)

private theorem w12192 : Span pairTest 12192 12224 :=
  Span.check (by decide +kernel)

private theorem w12224 : Span pairTest 12224 12256 :=
  Span.check (by decide +kernel)

private theorem w12256 : Span pairTest 12256 12288 :=
  Span.check (by decide +kernel)

private theorem w12288 : Span pairTest 12288 12320 :=
  Span.check (by decide +kernel)

private theorem w12320 : Span pairTest 12320 12346 :=
  Span.check (by decide +kernel)

theorem pairCover : Span pairTest 0 12346 :=
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w0
  (Span.join
  w32
  w64))
  (Span.join
  w96
  (Span.join
  w128
  w160)))
  (Span.join
  (Span.join
  w192
  (Span.join
  w224
  w256))
  (Span.join
  w288
  (Span.join
  w320
  w352))))
  (Span.join
  (Span.join
  (Span.join
  w384
  (Span.join
  w416
  w448))
  (Span.join
  w480
  (Span.join
  w512
  w544)))
  (Span.join
  (Span.join
  w576
  (Span.join
  w608
  w640))
  (Span.join
  w672
  (Span.join
  w704
  w736)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w768
  (Span.join
  w800
  w832))
  (Span.join
  w864
  (Span.join
  w896
  w928)))
  (Span.join
  (Span.join
  w960
  (Span.join
  w992
  w1024))
  (Span.join
  w1056
  (Span.join
  w1088
  w1120))))
  (Span.join
  (Span.join
  (Span.join
  w1152
  (Span.join
  w1184
  w1216))
  (Span.join
  w1248
  (Span.join
  w1280
  w1312)))
  (Span.join
  (Span.join
  w1344
  (Span.join
  w1376
  w1408))
  (Span.join
  w1440
  (Span.join
  w1472
  w1504))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w1536
  (Span.join
  w1568
  w1600))
  (Span.join
  w1632
  (Span.join
  w1664
  w1696)))
  (Span.join
  (Span.join
  w1728
  (Span.join
  w1760
  w1792))
  (Span.join
  w1824
  (Span.join
  w1856
  w1888))))
  (Span.join
  (Span.join
  (Span.join
  w1920
  (Span.join
  w1952
  w1984))
  (Span.join
  w2016
  (Span.join
  w2048
  w2080)))
  (Span.join
  (Span.join
  w2112
  (Span.join
  w2144
  w2176))
  (Span.join
  w2208
  (Span.join
  w2240
  w2272)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w2304
  (Span.join
  w2336
  w2368))
  (Span.join
  w2400
  (Span.join
  w2432
  w2464)))
  (Span.join
  (Span.join
  w2496
  (Span.join
  w2528
  w2560))
  (Span.join
  w2592
  (Span.join
  w2624
  w2656))))
  (Span.join
  (Span.join
  (Span.join
  w2688
  (Span.join
  w2720
  w2752))
  (Span.join
  w2784
  (Span.join
  w2816
  w2848)))
  (Span.join
  (Span.join
  w2880
  (Span.join
  w2912
  w2944))
  (Span.join
  w2976
  (Span.join
  w3008
  w3040)))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w3072
  (Span.join
  w3104
  w3136))
  (Span.join
  w3168
  (Span.join
  w3200
  w3232)))
  (Span.join
  (Span.join
  w3264
  (Span.join
  w3296
  w3328))
  (Span.join
  w3360
  (Span.join
  w3392
  w3424))))
  (Span.join
  (Span.join
  (Span.join
  w3456
  (Span.join
  w3488
  w3520))
  (Span.join
  w3552
  (Span.join
  w3584
  w3616)))
  (Span.join
  (Span.join
  w3648
  (Span.join
  w3680
  w3712))
  (Span.join
  w3744
  (Span.join
  w3776
  w3808)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w3840
  (Span.join
  w3872
  w3904))
  (Span.join
  w3936
  (Span.join
  w3968
  w4000)))
  (Span.join
  (Span.join
  w4032
  (Span.join
  w4064
  w4096))
  (Span.join
  w4128
  (Span.join
  w4160
  w4192))))
  (Span.join
  (Span.join
  (Span.join
  w4224
  (Span.join
  w4256
  w4288))
  (Span.join
  w4320
  (Span.join
  w4352
  w4384)))
  (Span.join
  (Span.join
  w4416
  (Span.join
  w4448
  w4480))
  (Span.join
  w4512
  (Span.join
  w4544
  w4576))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w4608
  (Span.join
  w4640
  w4672))
  (Span.join
  w4704
  (Span.join
  w4736
  w4768)))
  (Span.join
  (Span.join
  w4800
  (Span.join
  w4832
  w4864))
  (Span.join
  w4896
  (Span.join
  w4928
  w4960))))
  (Span.join
  (Span.join
  (Span.join
  w4992
  (Span.join
  w5024
  w5056))
  (Span.join
  w5088
  (Span.join
  w5120
  w5152)))
  (Span.join
  (Span.join
  w5184
  (Span.join
  w5216
  w5248))
  (Span.join
  w5280
  (Span.join
  w5312
  w5344)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w5376
  (Span.join
  w5408
  w5440))
  (Span.join
  w5472
  (Span.join
  w5504
  w5536)))
  (Span.join
  (Span.join
  w5568
  (Span.join
  w5600
  w5632))
  (Span.join
  w5664
  (Span.join
  w5696
  w5728))))
  (Span.join
  (Span.join
  (Span.join
  w5760
  (Span.join
  w5792
  w5824))
  (Span.join
  w5856
  (Span.join
  w5888
  w5920)))
  (Span.join
  (Span.join
  w5952
  (Span.join
  w5984
  w6016))
  (Span.join
  (Span.join
  w6048
  w6080)
  (Span.join
  w6112
  w6144))))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w6176
  (Span.join
  w6208
  w6240))
  (Span.join
  w6272
  (Span.join
  w6304
  w6336)))
  (Span.join
  (Span.join
  w6368
  (Span.join
  w6400
  w6432))
  (Span.join
  w6464
  (Span.join
  w6496
  w6528))))
  (Span.join
  (Span.join
  (Span.join
  w6560
  (Span.join
  w6592
  w6624))
  (Span.join
  w6656
  (Span.join
  w6688
  w6720)))
  (Span.join
  (Span.join
  w6752
  (Span.join
  w6784
  w6816))
  (Span.join
  w6848
  (Span.join
  w6880
  w6912)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w6944
  (Span.join
  w6976
  w7008))
  (Span.join
  w7040
  (Span.join
  w7072
  w7104)))
  (Span.join
  (Span.join
  w7136
  (Span.join
  w7168
  w7200))
  (Span.join
  w7232
  (Span.join
  w7264
  w7296))))
  (Span.join
  (Span.join
  (Span.join
  w7328
  (Span.join
  w7360
  w7392))
  (Span.join
  w7424
  (Span.join
  w7456
  w7488)))
  (Span.join
  (Span.join
  w7520
  (Span.join
  w7552
  w7584))
  (Span.join
  w7616
  (Span.join
  w7648
  w7680))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w7712
  (Span.join
  w7744
  w7776))
  (Span.join
  w7808
  (Span.join
  w7840
  w7872)))
  (Span.join
  (Span.join
  w7904
  (Span.join
  w7936
  w7968))
  (Span.join
  w8000
  (Span.join
  w8032
  w8064))))
  (Span.join
  (Span.join
  (Span.join
  w8096
  (Span.join
  w8128
  w8160))
  (Span.join
  w8192
  (Span.join
  w8224
  w8256)))
  (Span.join
  (Span.join
  w8288
  (Span.join
  w8320
  w8352))
  (Span.join
  w8384
  (Span.join
  w8416
  w8448)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w8480
  (Span.join
  w8512
  w8544))
  (Span.join
  w8576
  (Span.join
  w8608
  w8640)))
  (Span.join
  (Span.join
  w8672
  (Span.join
  w8704
  w8736))
  (Span.join
  w8768
  (Span.join
  w8800
  w8832))))
  (Span.join
  (Span.join
  (Span.join
  w8864
  (Span.join
  w8896
  w8928))
  (Span.join
  w8960
  (Span.join
  w8992
  w9024)))
  (Span.join
  (Span.join
  w9056
  (Span.join
  w9088
  w9120))
  (Span.join
  w9152
  (Span.join
  w9184
  w9216)))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w9248
  (Span.join
  w9280
  w9312))
  (Span.join
  w9344
  (Span.join
  w9376
  w9408)))
  (Span.join
  (Span.join
  w9440
  (Span.join
  w9472
  w9504))
  (Span.join
  w9536
  (Span.join
  w9568
  w9600))))
  (Span.join
  (Span.join
  (Span.join
  w9632
  (Span.join
  w9664
  w9696))
  (Span.join
  w9728
  (Span.join
  w9760
  w9792)))
  (Span.join
  (Span.join
  w9824
  (Span.join
  w9856
  w9888))
  (Span.join
  w9920
  (Span.join
  w9952
  w9984)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w10016
  (Span.join
  w10048
  w10080))
  (Span.join
  w10112
  (Span.join
  w10144
  w10176)))
  (Span.join
  (Span.join
  w10208
  (Span.join
  w10240
  w10272))
  (Span.join
  w10304
  (Span.join
  w10336
  w10368))))
  (Span.join
  (Span.join
  (Span.join
  w10400
  (Span.join
  w10432
  w10464))
  (Span.join
  w10496
  (Span.join
  w10528
  w10560)))
  (Span.join
  (Span.join
  w10592
  (Span.join
  w10624
  w10656))
  (Span.join
  w10688
  (Span.join
  w10720
  w10752))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w10784
  (Span.join
  w10816
  w10848))
  (Span.join
  w10880
  (Span.join
  w10912
  w10944)))
  (Span.join
  (Span.join
  w10976
  (Span.join
  w11008
  w11040))
  (Span.join
  w11072
  (Span.join
  w11104
  w11136))))
  (Span.join
  (Span.join
  (Span.join
  w11168
  (Span.join
  w11200
  w11232))
  (Span.join
  w11264
  (Span.join
  w11296
  w11328)))
  (Span.join
  (Span.join
  w11360
  (Span.join
  w11392
  w11424))
  (Span.join
  w11456
  (Span.join
  w11488
  w11520)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  w11552
  (Span.join
  w11584
  w11616))
  (Span.join
  w11648
  (Span.join
  w11680
  w11712)))
  (Span.join
  (Span.join
  w11744
  (Span.join
  w11776
  w11808))
  (Span.join
  w11840
  (Span.join
  w11872
  w11904))))
  (Span.join
  (Span.join
  (Span.join
  w11936
  (Span.join
  w11968
  w12000))
  (Span.join
  w12032
  (Span.join
  w12064
  w12096)))
  (Span.join
  (Span.join
  w12128
  (Span.join
  w12160
  w12192))
  (Span.join
  (Span.join
  w12224
  w12256)
  (Span.join
  w12288
  w12320)))))))))

end Comparison.Cover
