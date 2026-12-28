import RamseySeven.Marked.Contexts.Carousel
import RamseySeven.Certificates.Contexts.Cycles

namespace RamseySeven.Mark
open Comparison.Cover
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000
set_option Elab.async false

private theorem v0 : Span (cycleTest cycles) 0 32 := Span.check (by decide +kernel)
private theorem v32 : Span (cycleTest cycles) 32 64 := Span.check (by decide +kernel)
private theorem v64 : Span (cycleTest cycles) 64 96 := Span.check (by decide +kernel)
private theorem v96 : Span (cycleTest cycles) 96 128 := Span.check (by decide +kernel)
private theorem v128 : Span (cycleTest cycles) 128 160 := Span.check (by decide +kernel)
private theorem v160 : Span (cycleTest cycles) 160 192 := Span.check (by decide +kernel)
private theorem v192 : Span (cycleTest cycles) 192 224 := Span.check (by decide +kernel)
private theorem v224 : Span (cycleTest cycles) 224 256 := Span.check (by decide +kernel)
private theorem v256 : Span (cycleTest cycles) 256 288 := Span.check (by decide +kernel)
private theorem v288 : Span (cycleTest cycles) 288 320 := Span.check (by decide +kernel)
private theorem v320 : Span (cycleTest cycles) 320 352 := Span.check (by decide +kernel)
private theorem v352 : Span (cycleTest cycles) 352 384 := Span.check (by decide +kernel)
private theorem v384 : Span (cycleTest cycles) 384 416 := Span.check (by decide +kernel)
private theorem v416 : Span (cycleTest cycles) 416 448 := Span.check (by decide +kernel)
private theorem v448 : Span (cycleTest cycles) 448 480 := Span.check (by decide +kernel)
private theorem v480 : Span (cycleTest cycles) 480 512 := Span.check (by decide +kernel)
private theorem v512 : Span (cycleTest cycles) 512 544 := Span.check (by decide +kernel)
private theorem v544 : Span (cycleTest cycles) 544 576 := Span.check (by decide +kernel)
private theorem v576 : Span (cycleTest cycles) 576 608 := Span.check (by decide +kernel)
private theorem v608 : Span (cycleTest cycles) 608 640 := Span.check (by decide +kernel)
private theorem v640 : Span (cycleTest cycles) 640 672 := Span.check (by decide +kernel)
private theorem v672 : Span (cycleTest cycles) 672 704 := Span.check (by decide +kernel)
private theorem v704 : Span (cycleTest cycles) 704 736 := Span.check (by decide +kernel)
private theorem v736 : Span (cycleTest cycles) 736 768 := Span.check (by decide +kernel)
private theorem v768 : Span (cycleTest cycles) 768 800 := Span.check (by decide +kernel)
private theorem v800 : Span (cycleTest cycles) 800 832 := Span.check (by decide +kernel)
private theorem v832 : Span (cycleTest cycles) 832 864 := Span.check (by decide +kernel)
private theorem v864 : Span (cycleTest cycles) 864 896 := Span.check (by decide +kernel)
private theorem v896 : Span (cycleTest cycles) 896 928 := Span.check (by decide +kernel)
private theorem v928 : Span (cycleTest cycles) 928 960 := Span.check (by decide +kernel)
private theorem v960 : Span (cycleTest cycles) 960 992 := Span.check (by decide +kernel)
private theorem v992 : Span (cycleTest cycles) 992 1024 := Span.check (by decide +kernel)
private theorem v1024 : Span (cycleTest cycles) 1024 1056 := Span.check (by decide +kernel)
private theorem v1056 : Span (cycleTest cycles) 1056 1088 := Span.check (by decide +kernel)
private theorem v1088 : Span (cycleTest cycles) 1088 1120 := Span.check (by decide +kernel)
private theorem v1120 : Span (cycleTest cycles) 1120 1152 := Span.check (by decide +kernel)
private theorem v1152 : Span (cycleTest cycles) 1152 1184 := Span.check (by decide +kernel)
private theorem v1184 : Span (cycleTest cycles) 1184 1216 := Span.check (by decide +kernel)
private theorem v1216 : Span (cycleTest cycles) 1216 1248 := Span.check (by decide +kernel)
private theorem v1248 : Span (cycleTest cycles) 1248 1280 := Span.check (by decide +kernel)
private theorem v1280 : Span (cycleTest cycles) 1280 1312 := Span.check (by decide +kernel)
private theorem v1312 : Span (cycleTest cycles) 1312 1344 := Span.check (by decide +kernel)
private theorem v1344 : Span (cycleTest cycles) 1344 1376 := Span.check (by decide +kernel)
private theorem v1376 : Span (cycleTest cycles) 1376 1408 := Span.check (by decide +kernel)
private theorem v1408 : Span (cycleTest cycles) 1408 1440 := Span.check (by decide +kernel)
private theorem v1440 : Span (cycleTest cycles) 1440 1472 := Span.check (by decide +kernel)
private theorem v1472 : Span (cycleTest cycles) 1472 1504 := Span.check (by decide +kernel)
private theorem v1504 : Span (cycleTest cycles) 1504 1536 := Span.check (by decide +kernel)
private theorem v1536 : Span (cycleTest cycles) 1536 1568 := Span.check (by decide +kernel)
private theorem v1568 : Span (cycleTest cycles) 1568 1600 := Span.check (by decide +kernel)
private theorem v1600 : Span (cycleTest cycles) 1600 1632 := Span.check (by decide +kernel)
private theorem v1632 : Span (cycleTest cycles) 1632 1664 := Span.check (by decide +kernel)
private theorem v1664 : Span (cycleTest cycles) 1664 1696 := Span.check (by decide +kernel)
private theorem v1696 : Span (cycleTest cycles) 1696 1728 := Span.check (by decide +kernel)
private theorem v1728 : Span (cycleTest cycles) 1728 1760 := Span.check (by decide +kernel)
private theorem v1760 : Span (cycleTest cycles) 1760 1792 := Span.check (by decide +kernel)
private theorem v1792 : Span (cycleTest cycles) 1792 1824 := Span.check (by decide +kernel)
private theorem v1824 : Span (cycleTest cycles) 1824 1856 := Span.check (by decide +kernel)
private theorem v1856 : Span (cycleTest cycles) 1856 1888 := Span.check (by decide +kernel)
private theorem v1888 : Span (cycleTest cycles) 1888 1920 := Span.check (by decide +kernel)
private theorem v1920 : Span (cycleTest cycles) 1920 1952 := Span.check (by decide +kernel)
private theorem v1952 : Span (cycleTest cycles) 1952 1984 := Span.check (by decide +kernel)
private theorem v1984 : Span (cycleTest cycles) 1984 2016 := Span.check (by decide +kernel)
private theorem v2016 : Span (cycleTest cycles) 2016 2048 := Span.check (by decide +kernel)
private theorem v2048 : Span (cycleTest cycles) 2048 2080 := Span.check (by decide +kernel)
private theorem v2080 : Span (cycleTest cycles) 2080 2112 := Span.check (by decide +kernel)
private theorem v2112 : Span (cycleTest cycles) 2112 2144 := Span.check (by decide +kernel)
private theorem v2144 : Span (cycleTest cycles) 2144 2176 := Span.check (by decide +kernel)
private theorem v2176 : Span (cycleTest cycles) 2176 2208 := Span.check (by decide +kernel)
private theorem v2208 : Span (cycleTest cycles) 2208 2240 := Span.check (by decide +kernel)
private theorem v2240 : Span (cycleTest cycles) 2240 2272 := Span.check (by decide +kernel)
private theorem v2272 : Span (cycleTest cycles) 2272 2304 := Span.check (by decide +kernel)
private theorem v2304 : Span (cycleTest cycles) 2304 2336 := Span.check (by decide +kernel)
private theorem v2336 : Span (cycleTest cycles) 2336 2368 := Span.check (by decide +kernel)
private theorem v2368 : Span (cycleTest cycles) 2368 2400 := Span.check (by decide +kernel)
private theorem v2400 : Span (cycleTest cycles) 2400 2432 := Span.check (by decide +kernel)
private theorem v2432 : Span (cycleTest cycles) 2432 2464 := Span.check (by decide +kernel)
private theorem v2464 : Span (cycleTest cycles) 2464 2496 := Span.check (by decide +kernel)
private theorem v2496 : Span (cycleTest cycles) 2496 2528 := Span.check (by decide +kernel)
private theorem v2528 : Span (cycleTest cycles) 2528 2560 := Span.check (by decide +kernel)
private theorem v2560 : Span (cycleTest cycles) 2560 2592 := Span.check (by decide +kernel)
private theorem v2592 : Span (cycleTest cycles) 2592 2624 := Span.check (by decide +kernel)
private theorem v2624 : Span (cycleTest cycles) 2624 2656 := Span.check (by decide +kernel)
private theorem v2656 : Span (cycleTest cycles) 2656 2688 := Span.check (by decide +kernel)
private theorem v2688 : Span (cycleTest cycles) 2688 2720 := Span.check (by decide +kernel)
private theorem v2720 : Span (cycleTest cycles) 2720 2752 := Span.check (by decide +kernel)
private theorem v2752 : Span (cycleTest cycles) 2752 2784 := Span.check (by decide +kernel)
private theorem v2784 : Span (cycleTest cycles) 2784 2816 := Span.check (by decide +kernel)
private theorem v2816 : Span (cycleTest cycles) 2816 2848 := Span.check (by decide +kernel)
private theorem v2848 : Span (cycleTest cycles) 2848 2880 := Span.check (by decide +kernel)
private theorem v2880 : Span (cycleTest cycles) 2880 2912 := Span.check (by decide +kernel)
private theorem v2912 : Span (cycleTest cycles) 2912 2944 := Span.check (by decide +kernel)
private theorem v2944 : Span (cycleTest cycles) 2944 2976 := Span.check (by decide +kernel)
private theorem v2976 : Span (cycleTest cycles) 2976 3008 := Span.check (by decide +kernel)
private theorem v3008 : Span (cycleTest cycles) 3008 3040 := Span.check (by decide +kernel)
private theorem v3040 : Span (cycleTest cycles) 3040 3072 := Span.check (by decide +kernel)
private theorem v3072 : Span (cycleTest cycles) 3072 3104 := Span.check (by decide +kernel)
private theorem v3104 : Span (cycleTest cycles) 3104 3136 := Span.check (by decide +kernel)
private theorem v3136 : Span (cycleTest cycles) 3136 3168 := Span.check (by decide +kernel)
private theorem v3168 : Span (cycleTest cycles) 3168 3200 := Span.check (by decide +kernel)
private theorem v3200 : Span (cycleTest cycles) 3200 3232 := Span.check (by decide +kernel)
private theorem v3232 : Span (cycleTest cycles) 3232 3264 := Span.check (by decide +kernel)
private theorem v3264 : Span (cycleTest cycles) 3264 3296 := Span.check (by decide +kernel)
private theorem v3296 : Span (cycleTest cycles) 3296 3328 := Span.check (by decide +kernel)
private theorem v3328 : Span (cycleTest cycles) 3328 3360 := Span.check (by decide +kernel)
private theorem v3360 : Span (cycleTest cycles) 3360 3392 := Span.check (by decide +kernel)
private theorem v3392 : Span (cycleTest cycles) 3392 3424 := Span.check (by decide +kernel)
private theorem v3424 : Span (cycleTest cycles) 3424 3456 := Span.check (by decide +kernel)
private theorem v3456 : Span (cycleTest cycles) 3456 3488 := Span.check (by decide +kernel)
private theorem v3488 : Span (cycleTest cycles) 3488 3520 := Span.check (by decide +kernel)
private theorem v3520 : Span (cycleTest cycles) 3520 3552 := Span.check (by decide +kernel)
private theorem v3552 : Span (cycleTest cycles) 3552 3584 := Span.check (by decide +kernel)
private theorem v3584 : Span (cycleTest cycles) 3584 3616 := Span.check (by decide +kernel)
private theorem v3616 : Span (cycleTest cycles) 3616 3648 := Span.check (by decide +kernel)
private theorem v3648 : Span (cycleTest cycles) 3648 3680 := Span.check (by decide +kernel)
private theorem v3680 : Span (cycleTest cycles) 3680 3712 := Span.check (by decide +kernel)
private theorem v3712 : Span (cycleTest cycles) 3712 3744 := Span.check (by decide +kernel)
private theorem v3744 : Span (cycleTest cycles) 3744 3776 := Span.check (by decide +kernel)
private theorem v3776 : Span (cycleTest cycles) 3776 3808 := Span.check (by decide +kernel)
private theorem v3808 : Span (cycleTest cycles) 3808 3840 := Span.check (by decide +kernel)
private theorem v3840 : Span (cycleTest cycles) 3840 3872 := Span.check (by decide +kernel)
private theorem v3872 : Span (cycleTest cycles) 3872 3904 := Span.check (by decide +kernel)
private theorem v3904 : Span (cycleTest cycles) 3904 3936 := Span.check (by decide +kernel)
private theorem v3936 : Span (cycleTest cycles) 3936 3968 := Span.check (by decide +kernel)
private theorem v3968 : Span (cycleTest cycles) 3968 4000 := Span.check (by decide +kernel)
private theorem v4000 : Span (cycleTest cycles) 4000 4032 := Span.check (by decide +kernel)
private theorem v4032 : Span (cycleTest cycles) 4032 4064 := Span.check (by decide +kernel)
private theorem v4064 : Span (cycleTest cycles) 4064 4096 := Span.check (by decide +kernel)
private theorem v4096 : Span (cycleTest cycles) 4096 4128 := Span.check (by decide +kernel)
private theorem v4128 : Span (cycleTest cycles) 4128 4160 := Span.check (by decide +kernel)
private theorem v4160 : Span (cycleTest cycles) 4160 4192 := Span.check (by decide +kernel)
private theorem v4192 : Span (cycleTest cycles) 4192 4224 := Span.check (by decide +kernel)
private theorem v4224 : Span (cycleTest cycles) 4224 4256 := Span.check (by decide +kernel)
private theorem v4256 : Span (cycleTest cycles) 4256 4288 := Span.check (by decide +kernel)
private theorem v4288 : Span (cycleTest cycles) 4288 4320 := Span.check (by decide +kernel)
private theorem v4320 : Span (cycleTest cycles) 4320 4352 := Span.check (by decide +kernel)
private theorem v4352 : Span (cycleTest cycles) 4352 4384 := Span.check (by decide +kernel)
private theorem v4384 : Span (cycleTest cycles) 4384 4416 := Span.check (by decide +kernel)
private theorem v4416 : Span (cycleTest cycles) 4416 4448 := Span.check (by decide +kernel)
private theorem v4448 : Span (cycleTest cycles) 4448 4480 := Span.check (by decide +kernel)
private theorem v4480 : Span (cycleTest cycles) 4480 4512 := Span.check (by decide +kernel)
private theorem v4512 : Span (cycleTest cycles) 4512 4544 := Span.check (by decide +kernel)
private theorem v4544 : Span (cycleTest cycles) 4544 4576 := Span.check (by decide +kernel)
private theorem v4576 : Span (cycleTest cycles) 4576 4608 := Span.check (by decide +kernel)
private theorem v4608 : Span (cycleTest cycles) 4608 4640 := Span.check (by decide +kernel)
private theorem v4640 : Span (cycleTest cycles) 4640 4672 := Span.check (by decide +kernel)
private theorem v4672 : Span (cycleTest cycles) 4672 4704 := Span.check (by decide +kernel)
private theorem v4704 : Span (cycleTest cycles) 4704 4736 := Span.check (by decide +kernel)
private theorem v4736 : Span (cycleTest cycles) 4736 4768 := Span.check (by decide +kernel)
private theorem v4768 : Span (cycleTest cycles) 4768 4800 := Span.check (by decide +kernel)
private theorem v4800 : Span (cycleTest cycles) 4800 4832 := Span.check (by decide +kernel)
private theorem v4832 : Span (cycleTest cycles) 4832 4864 := Span.check (by decide +kernel)
private theorem v4864 : Span (cycleTest cycles) 4864 4896 := Span.check (by decide +kernel)
private theorem v4896 : Span (cycleTest cycles) 4896 4928 := Span.check (by decide +kernel)
private theorem v4928 : Span (cycleTest cycles) 4928 4960 := Span.check (by decide +kernel)
private theorem v4960 : Span (cycleTest cycles) 4960 4992 := Span.check (by decide +kernel)
private theorem v4992 : Span (cycleTest cycles) 4992 5024 := Span.check (by decide +kernel)
private theorem v5024 : Span (cycleTest cycles) 5024 5056 := Span.check (by decide +kernel)
private theorem v5056 : Span (cycleTest cycles) 5056 5088 := Span.check (by decide +kernel)
private theorem v5088 : Span (cycleTest cycles) 5088 5120 := Span.check (by decide +kernel)
private theorem v5120 : Span (cycleTest cycles) 5120 5152 := Span.check (by decide +kernel)
private theorem v5152 : Span (cycleTest cycles) 5152 5184 := Span.check (by decide +kernel)
private theorem v5184 : Span (cycleTest cycles) 5184 5216 := Span.check (by decide +kernel)
private theorem v5216 : Span (cycleTest cycles) 5216 5248 := Span.check (by decide +kernel)
private theorem v5248 : Span (cycleTest cycles) 5248 5280 := Span.check (by decide +kernel)
private theorem v5280 : Span (cycleTest cycles) 5280 5312 := Span.check (by decide +kernel)
private theorem v5312 : Span (cycleTest cycles) 5312 5344 := Span.check (by decide +kernel)
private theorem v5344 : Span (cycleTest cycles) 5344 5376 := Span.check (by decide +kernel)
private theorem v5376 : Span (cycleTest cycles) 5376 5408 := Span.check (by decide +kernel)
private theorem v5408 : Span (cycleTest cycles) 5408 5440 := Span.check (by decide +kernel)
private theorem v5440 : Span (cycleTest cycles) 5440 5472 := Span.check (by decide +kernel)
private theorem v5472 : Span (cycleTest cycles) 5472 5504 := Span.check (by decide +kernel)
private theorem v5504 : Span (cycleTest cycles) 5504 5536 := Span.check (by decide +kernel)
private theorem v5536 : Span (cycleTest cycles) 5536 5568 := Span.check (by decide +kernel)
private theorem v5568 : Span (cycleTest cycles) 5568 5600 := Span.check (by decide +kernel)
private theorem v5600 : Span (cycleTest cycles) 5600 5632 := Span.check (by decide +kernel)
private theorem v5632 : Span (cycleTest cycles) 5632 5664 := Span.check (by decide +kernel)
private theorem v5664 : Span (cycleTest cycles) 5664 5696 := Span.check (by decide +kernel)
private theorem v5696 : Span (cycleTest cycles) 5696 5728 := Span.check (by decide +kernel)
private theorem v5728 : Span (cycleTest cycles) 5728 5760 := Span.check (by decide +kernel)
private theorem v5760 : Span (cycleTest cycles) 5760 5792 := Span.check (by decide +kernel)
private theorem v5792 : Span (cycleTest cycles) 5792 5824 := Span.check (by decide +kernel)
private theorem v5824 : Span (cycleTest cycles) 5824 5856 := Span.check (by decide +kernel)
private theorem v5856 : Span (cycleTest cycles) 5856 5888 := Span.check (by decide +kernel)
private theorem v5888 : Span (cycleTest cycles) 5888 5920 := Span.check (by decide +kernel)
private theorem v5920 : Span (cycleTest cycles) 5920 5952 := Span.check (by decide +kernel)
private theorem v5952 : Span (cycleTest cycles) 5952 5984 := Span.check (by decide +kernel)
private theorem v5984 : Span (cycleTest cycles) 5984 6016 := Span.check (by decide +kernel)
private theorem v6016 : Span (cycleTest cycles) 6016 6048 := Span.check (by decide +kernel)
private theorem v6048 : Span (cycleTest cycles) 6048 6080 := Span.check (by decide +kernel)
private theorem v6080 : Span (cycleTest cycles) 6080 6112 := Span.check (by decide +kernel)
private theorem v6112 : Span (cycleTest cycles) 6112 6144 := Span.check (by decide +kernel)
private theorem v6144 : Span (cycleTest cycles) 6144 6176 := Span.check (by decide +kernel)
private theorem v6176 : Span (cycleTest cycles) 6176 6208 := Span.check (by decide +kernel)
private theorem v6208 : Span (cycleTest cycles) 6208 6240 := Span.check (by decide +kernel)
private theorem v6240 : Span (cycleTest cycles) 6240 6272 := Span.check (by decide +kernel)
private theorem v6272 : Span (cycleTest cycles) 6272 6304 := Span.check (by decide +kernel)
private theorem v6304 : Span (cycleTest cycles) 6304 6336 := Span.check (by decide +kernel)
private theorem v6336 : Span (cycleTest cycles) 6336 6368 := Span.check (by decide +kernel)
private theorem v6368 : Span (cycleTest cycles) 6368 6400 := Span.check (by decide +kernel)
private theorem v6400 : Span (cycleTest cycles) 6400 6432 := Span.check (by decide +kernel)
private theorem v6432 : Span (cycleTest cycles) 6432 6464 := Span.check (by decide +kernel)
private theorem v6464 : Span (cycleTest cycles) 6464 6496 := Span.check (by decide +kernel)
private theorem v6496 : Span (cycleTest cycles) 6496 6528 := Span.check (by decide +kernel)
private theorem v6528 : Span (cycleTest cycles) 6528 6560 := Span.check (by decide +kernel)
private theorem v6560 : Span (cycleTest cycles) 6560 6592 := Span.check (by decide +kernel)
private theorem v6592 : Span (cycleTest cycles) 6592 6624 := Span.check (by decide +kernel)
private theorem v6624 : Span (cycleTest cycles) 6624 6656 := Span.check (by decide +kernel)
private theorem v6656 : Span (cycleTest cycles) 6656 6688 := Span.check (by decide +kernel)
private theorem v6688 : Span (cycleTest cycles) 6688 6720 := Span.check (by decide +kernel)
private theorem v6720 : Span (cycleTest cycles) 6720 6752 := Span.check (by decide +kernel)
private theorem v6752 : Span (cycleTest cycles) 6752 6784 := Span.check (by decide +kernel)
private theorem v6784 : Span (cycleTest cycles) 6784 6816 := Span.check (by decide +kernel)
private theorem v6816 : Span (cycleTest cycles) 6816 6848 := Span.check (by decide +kernel)
private theorem v6848 : Span (cycleTest cycles) 6848 6880 := Span.check (by decide +kernel)

theorem doneMotion0 : Span (cycleTest cycles) 0 6880 :=
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v0
  (Span.join
  v32
  v64))
  (Span.join
  v96
  (Span.join
  v128
  v160)))
  (Span.join
  (Span.join
  v192
  (Span.join
  v224
  v256))
  (Span.join
  (Span.join
  v288
  v320)
  (Span.join
  v352
  v384))))
  (Span.join
  (Span.join
  (Span.join
  v416
  (Span.join
  v448
  v480))
  (Span.join
  v512
  (Span.join
  v544
  v576)))
  (Span.join
  (Span.join
  v608
  (Span.join
  v640
  v672))
  (Span.join
  (Span.join
  v704
  v736)
  (Span.join
  v768
  v800)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v832
  (Span.join
  v864
  v896))
  (Span.join
  v928
  (Span.join
  v960
  v992)))
  (Span.join
  (Span.join
  v1024
  (Span.join
  v1056
  v1088))
  (Span.join
  (Span.join
  v1120
  v1152)
  (Span.join
  v1184
  v1216))))
  (Span.join
  (Span.join
  (Span.join
  v1248
  (Span.join
  v1280
  v1312))
  (Span.join
  (Span.join
  v1344
  v1376)
  (Span.join
  v1408
  v1440)))
  (Span.join
  (Span.join
  v1472
  (Span.join
  v1504
  v1536))
  (Span.join
  (Span.join
  v1568
  v1600)
  (Span.join
  v1632
  v1664))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v1696
  (Span.join
  v1728
  v1760))
  (Span.join
  v1792
  (Span.join
  v1824
  v1856)))
  (Span.join
  (Span.join
  v1888
  (Span.join
  v1920
  v1952))
  (Span.join
  (Span.join
  v1984
  v2016)
  (Span.join
  v2048
  v2080))))
  (Span.join
  (Span.join
  (Span.join
  v2112
  (Span.join
  v2144
  v2176))
  (Span.join
  (Span.join
  v2208
  v2240)
  (Span.join
  v2272
  v2304)))
  (Span.join
  (Span.join
  v2336
  (Span.join
  v2368
  v2400))
  (Span.join
  (Span.join
  v2432
  v2464)
  (Span.join
  v2496
  v2528)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v2560
  (Span.join
  v2592
  v2624))
  (Span.join
  v2656
  (Span.join
  v2688
  v2720)))
  (Span.join
  (Span.join
  v2752
  (Span.join
  v2784
  v2816))
  (Span.join
  (Span.join
  v2848
  v2880)
  (Span.join
  v2912
  v2944))))
  (Span.join
  (Span.join
  (Span.join
  v2976
  (Span.join
  v3008
  v3040))
  (Span.join
  (Span.join
  v3072
  v3104)
  (Span.join
  v3136
  v3168)))
  (Span.join
  (Span.join
  v3200
  (Span.join
  v3232
  v3264))
  (Span.join
  (Span.join
  v3296
  v3328)
  (Span.join
  v3360
  v3392)))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v3424
  (Span.join
  v3456
  v3488))
  (Span.join
  v3520
  (Span.join
  v3552
  v3584)))
  (Span.join
  (Span.join
  v3616
  (Span.join
  v3648
  v3680))
  (Span.join
  (Span.join
  v3712
  v3744)
  (Span.join
  v3776
  v3808))))
  (Span.join
  (Span.join
  (Span.join
  v3840
  (Span.join
  v3872
  v3904))
  (Span.join
  (Span.join
  v3936
  v3968)
  (Span.join
  v4000
  v4032)))
  (Span.join
  (Span.join
  v4064
  (Span.join
  v4096
  v4128))
  (Span.join
  (Span.join
  v4160
  v4192)
  (Span.join
  v4224
  v4256)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v4288
  (Span.join
  v4320
  v4352))
  (Span.join
  v4384
  (Span.join
  v4416
  v4448)))
  (Span.join
  (Span.join
  v4480
  (Span.join
  v4512
  v4544))
  (Span.join
  (Span.join
  v4576
  v4608)
  (Span.join
  v4640
  v4672))))
  (Span.join
  (Span.join
  (Span.join
  v4704
  (Span.join
  v4736
  v4768))
  (Span.join
  (Span.join
  v4800
  v4832)
  (Span.join
  v4864
  v4896)))
  (Span.join
  (Span.join
  v4928
  (Span.join
  v4960
  v4992))
  (Span.join
  (Span.join
  v5024
  v5056)
  (Span.join
  v5088
  v5120))))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v5152
  (Span.join
  v5184
  v5216))
  (Span.join
  v5248
  (Span.join
  v5280
  v5312)))
  (Span.join
  (Span.join
  v5344
  (Span.join
  v5376
  v5408))
  (Span.join
  (Span.join
  v5440
  v5472)
  (Span.join
  v5504
  v5536))))
  (Span.join
  (Span.join
  (Span.join
  v5568
  (Span.join
  v5600
  v5632))
  (Span.join
  (Span.join
  v5664
  v5696)
  (Span.join
  v5728
  v5760)))
  (Span.join
  (Span.join
  v5792
  (Span.join
  v5824
  v5856))
  (Span.join
  (Span.join
  v5888
  v5920)
  (Span.join
  v5952
  v5984)))))
  (Span.join
  (Span.join
  (Span.join
  (Span.join
  v6016
  (Span.join
  v6048
  v6080))
  (Span.join
  v6112
  (Span.join
  v6144
  v6176)))
  (Span.join
  (Span.join
  v6208
  (Span.join
  v6240
  v6272))
  (Span.join
  (Span.join
  v6304
  v6336)
  (Span.join
  v6368
  v6400))))
  (Span.join
  (Span.join
  (Span.join
  v6432
  (Span.join
  v6464
  v6496))
  (Span.join
  (Span.join
  v6528
  v6560)
  (Span.join
  v6592
  v6624)))
  (Span.join
  (Span.join
  v6656
  (Span.join
  v6688
  v6720))
  (Span.join
  (Span.join
  v6752
  v6784)
  (Span.join
  v6816
  v6848))))))))

end RamseySeven.Mark
