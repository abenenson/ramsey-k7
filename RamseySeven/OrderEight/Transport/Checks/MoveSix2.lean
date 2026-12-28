import RamseySeven.OrderEight.Transport.Motions
import RamseySeven.OrderEight.Lookup.Geometry
import RamseySeven.OrderEight.Coverage.PairCheck

/-! # Checking transports of the selector lists and column maps -/

namespace RamseySeven.Lookup
open Comparison.Cover
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem c6_2_0 : Span (matchColumns l6 move6_2) 0 32 := Span.check (by decide +kernel)
private theorem c6_2_32 : Span (matchColumns l6 move6_2) 32 64 := Span.check (by decide +kernel)
private theorem c6_2_64 : Span (matchColumns l6 move6_2) 64 96 := Span.check (by decide +kernel)
private theorem c6_2_96 : Span (matchColumns l6 move6_2) 96 128 := Span.check (by decide +kernel)
private theorem c6_2_128 : Span (matchColumns l6 move6_2) 128 160 := Span.check (by decide +kernel)
private theorem c6_2_160 : Span (matchColumns l6 move6_2) 160 192 := Span.check (by decide +kernel)
private theorem c6_2_192 : Span (matchColumns l6 move6_2) 192 224 := Span.check (by decide +kernel)
private theorem c6_2_224 : Span (matchColumns l6 move6_2) 224 256 := Span.check (by decide +kernel)
private theorem c6_2_256 : Span (matchColumns l6 move6_2) 256 288 := Span.check (by decide +kernel)
private theorem c6_2_288 : Span (matchColumns l6 move6_2) 288 320 := Span.check (by decide +kernel)
private theorem c6_2_320 : Span (matchColumns l6 move6_2) 320 352 := Span.check (by decide +kernel)
private theorem c6_2_352 : Span (matchColumns l6 move6_2) 352 384 := Span.check (by decide +kernel)
private theorem c6_2_384 : Span (matchColumns l6 move6_2) 384 416 := Span.check (by decide +kernel)
private theorem c6_2_416 : Span (matchColumns l6 move6_2) 416 448 := Span.check (by decide +kernel)
private theorem c6_2_448 : Span (matchColumns l6 move6_2) 448 480 := Span.check (by decide +kernel)
private theorem c6_2_480 : Span (matchColumns l6 move6_2) 480 512 := Span.check (by decide +kernel)
private theorem c6_2_512 : Span (matchColumns l6 move6_2) 512 544 := Span.check (by decide +kernel)
private theorem c6_2_544 : Span (matchColumns l6 move6_2) 544 576 := Span.check (by decide +kernel)
private theorem c6_2_576 : Span (matchColumns l6 move6_2) 576 608 := Span.check (by decide +kernel)
private theorem c6_2_608 : Span (matchColumns l6 move6_2) 608 640 := Span.check (by decide +kernel)
private theorem c6_2_640 : Span (matchColumns l6 move6_2) 640 672 := Span.check (by decide +kernel)
private theorem c6_2_672 : Span (matchColumns l6 move6_2) 672 704 := Span.check (by decide +kernel)
private theorem c6_2_704 : Span (matchColumns l6 move6_2) 704 720 := Span.check (by decide +kernel)

private theorem columns6_2 : Span (matchColumns l6 move6_2) 0 720 :=
  (Span.join
    (Span.join
    (Span.join
    (Span.join
    c6_2_0
    c6_2_32)
    (Span.join
    c6_2_64
    (Span.join
    c6_2_96
    c6_2_128)))
    (Span.join
    (Span.join
    c6_2_160
    (Span.join
    c6_2_192
    c6_2_224))
    (Span.join
    c6_2_256
    (Span.join
    c6_2_288
    c6_2_320))))
    (Span.join
    (Span.join
    (Span.join
    c6_2_352
    (Span.join
    c6_2_384
    c6_2_416))
    (Span.join
    c6_2_448
    (Span.join
    c6_2_480
    c6_2_512)))
    (Span.join
    (Span.join
    c6_2_544
    (Span.join
    c6_2_576
    c6_2_608))
    (Span.join
    c6_2_640
    (Span.join
    c6_2_672
    c6_2_704)))))

private theorem r6_2_0 : Span (matchRows l6 move6_2) 0 16 := Span.check (by decide +kernel)
private theorem r6_2_16 : Span (matchRows l6 move6_2) 16 32 := Span.check (by decide +kernel)
private theorem r6_2_32 : Span (matchRows l6 move6_2) 32 48 := Span.check (by decide +kernel)
private theorem r6_2_48 : Span (matchRows l6 move6_2) 48 64 := Span.check (by decide +kernel)
private theorem r6_2_64 : Span (matchRows l6 move6_2) 64 80 := Span.check (by decide +kernel)
private theorem r6_2_80 : Span (matchRows l6 move6_2) 80 96 := Span.check (by decide +kernel)
private theorem r6_2_96 : Span (matchRows l6 move6_2) 96 112 := Span.check (by decide +kernel)
private theorem r6_2_112 : Span (matchRows l6 move6_2) 112 128 := Span.check (by decide +kernel)
private theorem r6_2_128 : Span (matchRows l6 move6_2) 128 144 := Span.check (by decide +kernel)
private theorem r6_2_144 : Span (matchRows l6 move6_2) 144 160 := Span.check (by decide +kernel)
private theorem r6_2_160 : Span (matchRows l6 move6_2) 160 176 := Span.check (by decide +kernel)
private theorem r6_2_176 : Span (matchRows l6 move6_2) 176 192 := Span.check (by decide +kernel)
private theorem r6_2_192 : Span (matchRows l6 move6_2) 192 208 := Span.check (by decide +kernel)
private theorem r6_2_208 : Span (matchRows l6 move6_2) 208 224 := Span.check (by decide +kernel)
private theorem r6_2_224 : Span (matchRows l6 move6_2) 224 240 := Span.check (by decide +kernel)
private theorem r6_2_240 : Span (matchRows l6 move6_2) 240 256 := Span.check (by decide +kernel)
private theorem r6_2_256 : Span (matchRows l6 move6_2) 256 320 := Span.check (by decide +kernel)
private theorem r6_2_320 : Span (matchRows l6 move6_2) 320 384 := Span.check (by decide +kernel)
private theorem r6_2_384 : Span (matchRows l6 move6_2) 384 448 := Span.check (by decide +kernel)
private theorem r6_2_448 : Span (matchRows l6 move6_2) 448 512 := Span.check (by decide +kernel)
private theorem r6_2_512 : Span (matchRows l6 move6_2) 512 576 := Span.check (by decide +kernel)
private theorem r6_2_576 : Span (matchRows l6 move6_2) 576 640 := Span.check (by decide +kernel)
private theorem r6_2_640 : Span (matchRows l6 move6_2) 640 704 := Span.check (by decide +kernel)
private theorem r6_2_704 : Span (matchRows l6 move6_2) 704 768 := Span.check (by decide +kernel)
private theorem r6_2_768 : Span (matchRows l6 move6_2) 768 832 := Span.check (by decide +kernel)
private theorem r6_2_832 : Span (matchRows l6 move6_2) 832 896 := Span.check (by decide +kernel)
private theorem r6_2_896 : Span (matchRows l6 move6_2) 896 960 := Span.check (by decide +kernel)
private theorem r6_2_960 : Span (matchRows l6 move6_2) 960 1024 := Span.check (by decide +kernel)
private theorem r6_2_1024 : Span (matchRows l6 move6_2) 1024 1088 := Span.check (by decide +kernel)
private theorem r6_2_1088 : Span (matchRows l6 move6_2) 1088 1152 := Span.check (by decide +kernel)
private theorem r6_2_1152 : Span (matchRows l6 move6_2) 1152 1216 := Span.check (by decide +kernel)
private theorem r6_2_1216 : Span (matchRows l6 move6_2) 1216 1280 := Span.check (by decide +kernel)
private theorem r6_2_1280 : Span (matchRows l6 move6_2) 1280 1344 := Span.check (by decide +kernel)
private theorem r6_2_1344 : Span (matchRows l6 move6_2) 1344 1408 := Span.check (by decide +kernel)
private theorem r6_2_1408 : Span (matchRows l6 move6_2) 1408 1472 := Span.check (by decide +kernel)
private theorem r6_2_1472 : Span (matchRows l6 move6_2) 1472 1536 := Span.check (by decide +kernel)
private theorem r6_2_1536 : Span (matchRows l6 move6_2) 1536 1600 := Span.check (by decide +kernel)
private theorem r6_2_1600 : Span (matchRows l6 move6_2) 1600 1664 := Span.check (by decide +kernel)
private theorem r6_2_1664 : Span (matchRows l6 move6_2) 1664 1728 := Span.check (by decide +kernel)
private theorem r6_2_1728 : Span (matchRows l6 move6_2) 1728 1792 := Span.check (by decide +kernel)
private theorem r6_2_1792 : Span (matchRows l6 move6_2) 1792 1856 := Span.check (by decide +kernel)
private theorem r6_2_1856 : Span (matchRows l6 move6_2) 1856 1920 := Span.check (by decide +kernel)
private theorem r6_2_1920 : Span (matchRows l6 move6_2) 1920 1984 := Span.check (by decide +kernel)
private theorem r6_2_1984 : Span (matchRows l6 move6_2) 1984 2048 := Span.check (by decide +kernel)
private theorem r6_2_2048 : Span (matchRows l6 move6_2) 2048 2112 := Span.check (by decide +kernel)
private theorem r6_2_2112 : Span (matchRows l6 move6_2) 2112 2176 := Span.check (by decide +kernel)
private theorem r6_2_2176 : Span (matchRows l6 move6_2) 2176 2240 := Span.check (by decide +kernel)
private theorem r6_2_2240 : Span (matchRows l6 move6_2) 2240 2304 := Span.check (by decide +kernel)
private theorem r6_2_2304 : Span (matchRows l6 move6_2) 2304 2368 := Span.check (by decide +kernel)
private theorem r6_2_2368 : Span (matchRows l6 move6_2) 2368 2432 := Span.check (by decide +kernel)
private theorem r6_2_2432 : Span (matchRows l6 move6_2) 2432 2496 := Span.check (by decide +kernel)
private theorem r6_2_2496 : Span (matchRows l6 move6_2) 2496 2560 := Span.check (by decide +kernel)
private theorem r6_2_2560 : Span (matchRows l6 move6_2) 2560 2624 := Span.check (by decide +kernel)
private theorem r6_2_2624 : Span (matchRows l6 move6_2) 2624 2688 := Span.check (by decide +kernel)
private theorem r6_2_2688 : Span (matchRows l6 move6_2) 2688 2752 := Span.check (by decide +kernel)
private theorem r6_2_2752 : Span (matchRows l6 move6_2) 2752 2816 := Span.check (by decide +kernel)
private theorem r6_2_2816 : Span (matchRows l6 move6_2) 2816 2880 := Span.check (by decide +kernel)
private theorem r6_2_2880 : Span (matchRows l6 move6_2) 2880 2944 := Span.check (by decide +kernel)
private theorem r6_2_2944 : Span (matchRows l6 move6_2) 2944 3008 := Span.check (by decide +kernel)
private theorem r6_2_3008 : Span (matchRows l6 move6_2) 3008 3072 := Span.check (by decide +kernel)
private theorem r6_2_3072 : Span (matchRows l6 move6_2) 3072 3136 := Span.check (by decide +kernel)
private theorem r6_2_3136 : Span (matchRows l6 move6_2) 3136 3200 := Span.check (by decide +kernel)
private theorem r6_2_3200 : Span (matchRows l6 move6_2) 3200 3264 := Span.check (by decide +kernel)
private theorem r6_2_3264 : Span (matchRows l6 move6_2) 3264 3328 := Span.check (by decide +kernel)
private theorem r6_2_3328 : Span (matchRows l6 move6_2) 3328 3392 := Span.check (by decide +kernel)
private theorem r6_2_3392 : Span (matchRows l6 move6_2) 3392 3456 := Span.check (by decide +kernel)
private theorem r6_2_3456 : Span (matchRows l6 move6_2) 3456 3520 := Span.check (by decide +kernel)
private theorem r6_2_3520 : Span (matchRows l6 move6_2) 3520 3584 := Span.check (by decide +kernel)
private theorem r6_2_3584 : Span (matchRows l6 move6_2) 3584 3648 := Span.check (by decide +kernel)
private theorem r6_2_3648 : Span (matchRows l6 move6_2) 3648 3712 := Span.check (by decide +kernel)
private theorem r6_2_3712 : Span (matchRows l6 move6_2) 3712 3776 := Span.check (by decide +kernel)
private theorem r6_2_3776 : Span (matchRows l6 move6_2) 3776 3840 := Span.check (by decide +kernel)
private theorem r6_2_3840 : Span (matchRows l6 move6_2) 3840 3904 := Span.check (by decide +kernel)
private theorem r6_2_3904 : Span (matchRows l6 move6_2) 3904 3968 := Span.check (by decide +kernel)
private theorem r6_2_3968 : Span (matchRows l6 move6_2) 3968 4032 := Span.check (by decide +kernel)
private theorem r6_2_4032 : Span (matchRows l6 move6_2) 4032 4096 := Span.check (by decide +kernel)
private theorem r6_2_4096 : Span (matchRows l6 move6_2) 4096 4160 := Span.check (by decide +kernel)
private theorem r6_2_4160 : Span (matchRows l6 move6_2) 4160 4224 := Span.check (by decide +kernel)
private theorem r6_2_4224 : Span (matchRows l6 move6_2) 4224 4288 := Span.check (by decide +kernel)
private theorem r6_2_4288 : Span (matchRows l6 move6_2) 4288 4352 := Span.check (by decide +kernel)
private theorem r6_2_4352 : Span (matchRows l6 move6_2) 4352 4416 := Span.check (by decide +kernel)
private theorem r6_2_4416 : Span (matchRows l6 move6_2) 4416 4480 := Span.check (by decide +kernel)
private theorem r6_2_4480 : Span (matchRows l6 move6_2) 4480 4544 := Span.check (by decide +kernel)
private theorem r6_2_4544 : Span (matchRows l6 move6_2) 4544 4608 := Span.check (by decide +kernel)
private theorem r6_2_4608 : Span (matchRows l6 move6_2) 4608 4672 := Span.check (by decide +kernel)
private theorem r6_2_4672 : Span (matchRows l6 move6_2) 4672 4736 := Span.check (by decide +kernel)
private theorem r6_2_4736 : Span (matchRows l6 move6_2) 4736 4800 := Span.check (by decide +kernel)
private theorem r6_2_4800 : Span (matchRows l6 move6_2) 4800 4864 := Span.check (by decide +kernel)
private theorem r6_2_4864 : Span (matchRows l6 move6_2) 4864 4928 := Span.check (by decide +kernel)
private theorem r6_2_4928 : Span (matchRows l6 move6_2) 4928 4992 := Span.check (by decide +kernel)
private theorem r6_2_4992 : Span (matchRows l6 move6_2) 4992 5056 := Span.check (by decide +kernel)
private theorem r6_2_5056 : Span (matchRows l6 move6_2) 5056 5120 := Span.check (by decide +kernel)
private theorem r6_2_5120 : Span (matchRows l6 move6_2) 5120 5184 := Span.check (by decide +kernel)
private theorem r6_2_5184 : Span (matchRows l6 move6_2) 5184 5248 := Span.check (by decide +kernel)
private theorem r6_2_5248 : Span (matchRows l6 move6_2) 5248 5312 := Span.check (by decide +kernel)
private theorem r6_2_5312 : Span (matchRows l6 move6_2) 5312 5376 := Span.check (by decide +kernel)
private theorem r6_2_5376 : Span (matchRows l6 move6_2) 5376 5440 := Span.check (by decide +kernel)
private theorem r6_2_5440 : Span (matchRows l6 move6_2) 5440 5504 := Span.check (by decide +kernel)
private theorem r6_2_5504 : Span (matchRows l6 move6_2) 5504 5568 := Span.check (by decide +kernel)
private theorem r6_2_5568 : Span (matchRows l6 move6_2) 5568 5632 := Span.check (by decide +kernel)
private theorem r6_2_5632 : Span (matchRows l6 move6_2) 5632 5696 := Span.check (by decide +kernel)
private theorem r6_2_5696 : Span (matchRows l6 move6_2) 5696 5760 := Span.check (by decide +kernel)
private theorem r6_2_5760 : Span (matchRows l6 move6_2) 5760 5824 := Span.check (by decide +kernel)
private theorem r6_2_5824 : Span (matchRows l6 move6_2) 5824 5888 := Span.check (by decide +kernel)
private theorem r6_2_5888 : Span (matchRows l6 move6_2) 5888 5952 := Span.check (by decide +kernel)
private theorem r6_2_5952 : Span (matchRows l6 move6_2) 5952 6016 := Span.check (by decide +kernel)
private theorem r6_2_6016 : Span (matchRows l6 move6_2) 6016 6080 := Span.check (by decide +kernel)
private theorem r6_2_6080 : Span (matchRows l6 move6_2) 6080 6144 := Span.check (by decide +kernel)
private theorem r6_2_6144 : Span (matchRows l6 move6_2) 6144 6208 := Span.check (by decide +kernel)
private theorem r6_2_6208 : Span (matchRows l6 move6_2) 6208 6272 := Span.check (by decide +kernel)
private theorem r6_2_6272 : Span (matchRows l6 move6_2) 6272 6336 := Span.check (by decide +kernel)
private theorem r6_2_6336 : Span (matchRows l6 move6_2) 6336 6400 := Span.check (by decide +kernel)
private theorem r6_2_6400 : Span (matchRows l6 move6_2) 6400 6464 := Span.check (by decide +kernel)
private theorem r6_2_6464 : Span (matchRows l6 move6_2) 6464 6528 := Span.check (by decide +kernel)
private theorem r6_2_6528 : Span (matchRows l6 move6_2) 6528 6592 := Span.check (by decide +kernel)
private theorem r6_2_6592 : Span (matchRows l6 move6_2) 6592 6656 := Span.check (by decide +kernel)
private theorem r6_2_6656 : Span (matchRows l6 move6_2) 6656 6720 := Span.check (by decide +kernel)
private theorem r6_2_6720 : Span (matchRows l6 move6_2) 6720 6784 := Span.check (by decide +kernel)
private theorem r6_2_6784 : Span (matchRows l6 move6_2) 6784 6848 := Span.check (by decide +kernel)
private theorem r6_2_6848 : Span (matchRows l6 move6_2) 6848 6912 := Span.check (by decide +kernel)
private theorem r6_2_6912 : Span (matchRows l6 move6_2) 6912 6976 := Span.check (by decide +kernel)
private theorem r6_2_6976 : Span (matchRows l6 move6_2) 6976 7040 := Span.check (by decide +kernel)
private theorem r6_2_7040 : Span (matchRows l6 move6_2) 7040 7104 := Span.check (by decide +kernel)
private theorem r6_2_7104 : Span (matchRows l6 move6_2) 7104 7168 := Span.check (by decide +kernel)
private theorem r6_2_7168 : Span (matchRows l6 move6_2) 7168 7232 := Span.check (by decide +kernel)
private theorem r6_2_7232 : Span (matchRows l6 move6_2) 7232 7296 := Span.check (by decide +kernel)
private theorem r6_2_7296 : Span (matchRows l6 move6_2) 7296 7360 := Span.check (by decide +kernel)
private theorem r6_2_7360 : Span (matchRows l6 move6_2) 7360 7424 := Span.check (by decide +kernel)
private theorem r6_2_7424 : Span (matchRows l6 move6_2) 7424 7488 := Span.check (by decide +kernel)
private theorem r6_2_7488 : Span (matchRows l6 move6_2) 7488 7552 := Span.check (by decide +kernel)
private theorem r6_2_7552 : Span (matchRows l6 move6_2) 7552 7616 := Span.check (by decide +kernel)
private theorem r6_2_7616 : Span (matchRows l6 move6_2) 7616 7680 := Span.check (by decide +kernel)
private theorem r6_2_7680 : Span (matchRows l6 move6_2) 7680 7744 := Span.check (by decide +kernel)
private theorem r6_2_7744 : Span (matchRows l6 move6_2) 7744 7808 := Span.check (by decide +kernel)
private theorem r6_2_7808 : Span (matchRows l6 move6_2) 7808 7872 := Span.check (by decide +kernel)
private theorem r6_2_7872 : Span (matchRows l6 move6_2) 7872 7936 := Span.check (by decide +kernel)
private theorem r6_2_7936 : Span (matchRows l6 move6_2) 7936 8000 := Span.check (by decide +kernel)
private theorem r6_2_8000 : Span (matchRows l6 move6_2) 8000 8064 := Span.check (by decide +kernel)
private theorem r6_2_8064 : Span (matchRows l6 move6_2) 8064 8128 := Span.check (by decide +kernel)
private theorem r6_2_8128 : Span (matchRows l6 move6_2) 8128 8192 := Span.check (by decide +kernel)
private theorem r6_2_8192 : Span (matchRows l6 move6_2) 8192 8256 := Span.check (by decide +kernel)
private theorem r6_2_8256 : Span (matchRows l6 move6_2) 8256 8320 := Span.check (by decide +kernel)
private theorem r6_2_8320 : Span (matchRows l6 move6_2) 8320 8384 := Span.check (by decide +kernel)
private theorem r6_2_8384 : Span (matchRows l6 move6_2) 8384 8448 := Span.check (by decide +kernel)
private theorem r6_2_8448 : Span (matchRows l6 move6_2) 8448 8512 := Span.check (by decide +kernel)
private theorem r6_2_8512 : Span (matchRows l6 move6_2) 8512 8576 := Span.check (by decide +kernel)
private theorem r6_2_8576 : Span (matchRows l6 move6_2) 8576 8640 := Span.check (by decide +kernel)
private theorem r6_2_8640 : Span (matchRows l6 move6_2) 8640 8704 := Span.check (by decide +kernel)
private theorem r6_2_8704 : Span (matchRows l6 move6_2) 8704 8768 := Span.check (by decide +kernel)
private theorem r6_2_8768 : Span (matchRows l6 move6_2) 8768 8832 := Span.check (by decide +kernel)
private theorem r6_2_8832 : Span (matchRows l6 move6_2) 8832 8896 := Span.check (by decide +kernel)
private theorem r6_2_8896 : Span (matchRows l6 move6_2) 8896 8960 := Span.check (by decide +kernel)
private theorem r6_2_8960 : Span (matchRows l6 move6_2) 8960 9024 := Span.check (by decide +kernel)
private theorem r6_2_9024 : Span (matchRows l6 move6_2) 9024 9088 := Span.check (by decide +kernel)
private theorem r6_2_9088 : Span (matchRows l6 move6_2) 9088 9152 := Span.check (by decide +kernel)
private theorem r6_2_9152 : Span (matchRows l6 move6_2) 9152 9216 := Span.check (by decide +kernel)
private theorem r6_2_9216 : Span (matchRows l6 move6_2) 9216 9280 := Span.check (by decide +kernel)
private theorem r6_2_9280 : Span (matchRows l6 move6_2) 9280 9344 := Span.check (by decide +kernel)
private theorem r6_2_9344 : Span (matchRows l6 move6_2) 9344 9408 := Span.check (by decide +kernel)
private theorem r6_2_9408 : Span (matchRows l6 move6_2) 9408 9472 := Span.check (by decide +kernel)
private theorem r6_2_9472 : Span (matchRows l6 move6_2) 9472 9536 := Span.check (by decide +kernel)
private theorem r6_2_9536 : Span (matchRows l6 move6_2) 9536 9600 := Span.check (by decide +kernel)
private theorem r6_2_9600 : Span (matchRows l6 move6_2) 9600 9664 := Span.check (by decide +kernel)
private theorem r6_2_9664 : Span (matchRows l6 move6_2) 9664 9728 := Span.check (by decide +kernel)
private theorem r6_2_9728 : Span (matchRows l6 move6_2) 9728 9792 := Span.check (by decide +kernel)
private theorem r6_2_9792 : Span (matchRows l6 move6_2) 9792 9856 := Span.check (by decide +kernel)
private theorem r6_2_9856 : Span (matchRows l6 move6_2) 9856 9920 := Span.check (by decide +kernel)
private theorem r6_2_9920 : Span (matchRows l6 move6_2) 9920 9984 := Span.check (by decide +kernel)
private theorem r6_2_9984 : Span (matchRows l6 move6_2) 9984 10048 := Span.check (by decide +kernel)
private theorem r6_2_10048 : Span (matchRows l6 move6_2) 10048 10112 := Span.check (by decide +kernel)
private theorem r6_2_10112 : Span (matchRows l6 move6_2) 10112 10176 := Span.check (by decide +kernel)
private theorem r6_2_10176 : Span (matchRows l6 move6_2) 10176 10240 := Span.check (by decide +kernel)
private theorem r6_2_10240 : Span (matchRows l6 move6_2) 10240 10304 := Span.check (by decide +kernel)
private theorem r6_2_10304 : Span (matchRows l6 move6_2) 10304 10368 := Span.check (by decide +kernel)
private theorem r6_2_10368 : Span (matchRows l6 move6_2) 10368 10432 := Span.check (by decide +kernel)
private theorem r6_2_10432 : Span (matchRows l6 move6_2) 10432 10496 := Span.check (by decide +kernel)
private theorem r6_2_10496 : Span (matchRows l6 move6_2) 10496 10560 := Span.check (by decide +kernel)
private theorem r6_2_10560 : Span (matchRows l6 move6_2) 10560 10624 := Span.check (by decide +kernel)
private theorem r6_2_10624 : Span (matchRows l6 move6_2) 10624 10688 := Span.check (by decide +kernel)
private theorem r6_2_10688 : Span (matchRows l6 move6_2) 10688 10752 := Span.check (by decide +kernel)
private theorem r6_2_10752 : Span (matchRows l6 move6_2) 10752 10816 := Span.check (by decide +kernel)
private theorem r6_2_10816 : Span (matchRows l6 move6_2) 10816 10880 := Span.check (by decide +kernel)
private theorem r6_2_10880 : Span (matchRows l6 move6_2) 10880 10944 := Span.check (by decide +kernel)
private theorem r6_2_10944 : Span (matchRows l6 move6_2) 10944 11008 := Span.check (by decide +kernel)
private theorem r6_2_11008 : Span (matchRows l6 move6_2) 11008 11072 := Span.check (by decide +kernel)
private theorem r6_2_11072 : Span (matchRows l6 move6_2) 11072 11136 := Span.check (by decide +kernel)
private theorem r6_2_11136 : Span (matchRows l6 move6_2) 11136 11200 := Span.check (by decide +kernel)
private theorem r6_2_11200 : Span (matchRows l6 move6_2) 11200 11264 := Span.check (by decide +kernel)
private theorem r6_2_11264 : Span (matchRows l6 move6_2) 11264 11328 := Span.check (by decide +kernel)
private theorem r6_2_11328 : Span (matchRows l6 move6_2) 11328 11392 := Span.check (by decide +kernel)
private theorem r6_2_11392 : Span (matchRows l6 move6_2) 11392 11456 := Span.check (by decide +kernel)
private theorem r6_2_11456 : Span (matchRows l6 move6_2) 11456 11520 := Span.check (by decide +kernel)
private theorem r6_2_11520 : Span (matchRows l6 move6_2) 11520 11584 := Span.check (by decide +kernel)
private theorem r6_2_11584 : Span (matchRows l6 move6_2) 11584 11648 := Span.check (by decide +kernel)
private theorem r6_2_11648 : Span (matchRows l6 move6_2) 11648 11712 := Span.check (by decide +kernel)
private theorem r6_2_11712 : Span (matchRows l6 move6_2) 11712 11776 := Span.check (by decide +kernel)
private theorem r6_2_11776 : Span (matchRows l6 move6_2) 11776 11840 := Span.check (by decide +kernel)
private theorem r6_2_11840 : Span (matchRows l6 move6_2) 11840 11904 := Span.check (by decide +kernel)
private theorem r6_2_11904 : Span (matchRows l6 move6_2) 11904 11968 := Span.check (by decide +kernel)
private theorem r6_2_11968 : Span (matchRows l6 move6_2) 11968 12032 := Span.check (by decide +kernel)
private theorem r6_2_12032 : Span (matchRows l6 move6_2) 12032 12096 := Span.check (by decide +kernel)
private theorem r6_2_12096 : Span (matchRows l6 move6_2) 12096 12160 := Span.check (by decide +kernel)
private theorem r6_2_12160 : Span (matchRows l6 move6_2) 12160 12224 := Span.check (by decide +kernel)
private theorem r6_2_12224 : Span (matchRows l6 move6_2) 12224 12288 := Span.check (by decide +kernel)
private theorem r6_2_12288 : Span (matchRows l6 move6_2) 12288 12352 := Span.check (by decide +kernel)
private theorem r6_2_12352 : Span (matchRows l6 move6_2) 12352 12416 := Span.check (by decide +kernel)
private theorem r6_2_12416 : Span (matchRows l6 move6_2) 12416 12480 := Span.check (by decide +kernel)
private theorem r6_2_12480 : Span (matchRows l6 move6_2) 12480 12544 := Span.check (by decide +kernel)
private theorem r6_2_12544 : Span (matchRows l6 move6_2) 12544 12608 := Span.check (by decide +kernel)
private theorem r6_2_12608 : Span (matchRows l6 move6_2) 12608 12672 := Span.check (by decide +kernel)
private theorem r6_2_12672 : Span (matchRows l6 move6_2) 12672 12736 := Span.check (by decide +kernel)
private theorem r6_2_12736 : Span (matchRows l6 move6_2) 12736 12800 := Span.check (by decide +kernel)
private theorem r6_2_12800 : Span (matchRows l6 move6_2) 12800 12864 := Span.check (by decide +kernel)
private theorem r6_2_12864 : Span (matchRows l6 move6_2) 12864 12928 := Span.check (by decide +kernel)
private theorem r6_2_12928 : Span (matchRows l6 move6_2) 12928 12992 := Span.check (by decide +kernel)
private theorem r6_2_12992 : Span (matchRows l6 move6_2) 12992 13056 := Span.check (by decide +kernel)
private theorem r6_2_13056 : Span (matchRows l6 move6_2) 13056 13120 := Span.check (by decide +kernel)
private theorem r6_2_13120 : Span (matchRows l6 move6_2) 13120 13184 := Span.check (by decide +kernel)
private theorem r6_2_13184 : Span (matchRows l6 move6_2) 13184 13248 := Span.check (by decide +kernel)
private theorem r6_2_13248 : Span (matchRows l6 move6_2) 13248 13312 := Span.check (by decide +kernel)
private theorem r6_2_13312 : Span (matchRows l6 move6_2) 13312 13376 := Span.check (by decide +kernel)
private theorem r6_2_13376 : Span (matchRows l6 move6_2) 13376 13440 := Span.check (by decide +kernel)
private theorem r6_2_13440 : Span (matchRows l6 move6_2) 13440 13504 := Span.check (by decide +kernel)
private theorem r6_2_13504 : Span (matchRows l6 move6_2) 13504 13568 := Span.check (by decide +kernel)
private theorem r6_2_13568 : Span (matchRows l6 move6_2) 13568 13632 := Span.check (by decide +kernel)
private theorem r6_2_13632 : Span (matchRows l6 move6_2) 13632 13696 := Span.check (by decide +kernel)
private theorem r6_2_13696 : Span (matchRows l6 move6_2) 13696 13760 := Span.check (by decide +kernel)
private theorem r6_2_13760 : Span (matchRows l6 move6_2) 13760 13824 := Span.check (by decide +kernel)
private theorem r6_2_13824 : Span (matchRows l6 move6_2) 13824 13888 := Span.check (by decide +kernel)
private theorem r6_2_13888 : Span (matchRows l6 move6_2) 13888 13952 := Span.check (by decide +kernel)
private theorem r6_2_13952 : Span (matchRows l6 move6_2) 13952 14016 := Span.check (by decide +kernel)
private theorem r6_2_14016 : Span (matchRows l6 move6_2) 14016 14080 := Span.check (by decide +kernel)
private theorem r6_2_14080 : Span (matchRows l6 move6_2) 14080 14144 := Span.check (by decide +kernel)
private theorem r6_2_14144 : Span (matchRows l6 move6_2) 14144 14208 := Span.check (by decide +kernel)
private theorem r6_2_14208 : Span (matchRows l6 move6_2) 14208 14272 := Span.check (by decide +kernel)
private theorem r6_2_14272 : Span (matchRows l6 move6_2) 14272 14336 := Span.check (by decide +kernel)
private theorem r6_2_14336 : Span (matchRows l6 move6_2) 14336 14400 := Span.check (by decide +kernel)
private theorem r6_2_14400 : Span (matchRows l6 move6_2) 14400 14464 := Span.check (by decide +kernel)
private theorem r6_2_14464 : Span (matchRows l6 move6_2) 14464 14528 := Span.check (by decide +kernel)
private theorem r6_2_14528 : Span (matchRows l6 move6_2) 14528 14592 := Span.check (by decide +kernel)
private theorem r6_2_14592 : Span (matchRows l6 move6_2) 14592 14656 := Span.check (by decide +kernel)
private theorem r6_2_14656 : Span (matchRows l6 move6_2) 14656 14720 := Span.check (by decide +kernel)
private theorem r6_2_14720 : Span (matchRows l6 move6_2) 14720 14784 := Span.check (by decide +kernel)
private theorem r6_2_14784 : Span (matchRows l6 move6_2) 14784 14848 := Span.check (by decide +kernel)
private theorem r6_2_14848 : Span (matchRows l6 move6_2) 14848 14912 := Span.check (by decide +kernel)
private theorem r6_2_14912 : Span (matchRows l6 move6_2) 14912 14976 := Span.check (by decide +kernel)
private theorem r6_2_14976 : Span (matchRows l6 move6_2) 14976 15040 := Span.check (by decide +kernel)
private theorem r6_2_15040 : Span (matchRows l6 move6_2) 15040 15104 := Span.check (by decide +kernel)
private theorem r6_2_15104 : Span (matchRows l6 move6_2) 15104 15168 := Span.check (by decide +kernel)
private theorem r6_2_15168 : Span (matchRows l6 move6_2) 15168 15232 := Span.check (by decide +kernel)
private theorem r6_2_15232 : Span (matchRows l6 move6_2) 15232 15296 := Span.check (by decide +kernel)
private theorem r6_2_15296 : Span (matchRows l6 move6_2) 15296 15360 := Span.check (by decide +kernel)
private theorem r6_2_15360 : Span (matchRows l6 move6_2) 15360 15424 := Span.check (by decide +kernel)
private theorem r6_2_15424 : Span (matchRows l6 move6_2) 15424 15488 := Span.check (by decide +kernel)
private theorem r6_2_15488 : Span (matchRows l6 move6_2) 15488 15552 := Span.check (by decide +kernel)
private theorem r6_2_15552 : Span (matchRows l6 move6_2) 15552 15616 := Span.check (by decide +kernel)
private theorem r6_2_15616 : Span (matchRows l6 move6_2) 15616 15680 := Span.check (by decide +kernel)
private theorem r6_2_15680 : Span (matchRows l6 move6_2) 15680 15744 := Span.check (by decide +kernel)
private theorem r6_2_15744 : Span (matchRows l6 move6_2) 15744 15808 := Span.check (by decide +kernel)
private theorem r6_2_15808 : Span (matchRows l6 move6_2) 15808 15872 := Span.check (by decide +kernel)
private theorem r6_2_15872 : Span (matchRows l6 move6_2) 15872 15936 := Span.check (by decide +kernel)
private theorem r6_2_15936 : Span (matchRows l6 move6_2) 15936 16000 := Span.check (by decide +kernel)
private theorem r6_2_16000 : Span (matchRows l6 move6_2) 16000 16064 := Span.check (by decide +kernel)
private theorem r6_2_16064 : Span (matchRows l6 move6_2) 16064 16128 := Span.check (by decide +kernel)
private theorem r6_2_16128 : Span (matchRows l6 move6_2) 16128 16192 := Span.check (by decide +kernel)
private theorem r6_2_16192 : Span (matchRows l6 move6_2) 16192 16256 := Span.check (by decide +kernel)
private theorem r6_2_16256 : Span (matchRows l6 move6_2) 16256 16320 := Span.check (by decide +kernel)
private theorem r6_2_16320 : Span (matchRows l6 move6_2) 16320 16384 := Span.check (by decide +kernel)
private theorem r6_2_16384 : Span (matchRows l6 move6_2) 16384 16448 := Span.check (by decide +kernel)
private theorem r6_2_16448 : Span (matchRows l6 move6_2) 16448 16512 := Span.check (by decide +kernel)
private theorem r6_2_16512 : Span (matchRows l6 move6_2) 16512 16576 := Span.check (by decide +kernel)
private theorem r6_2_16576 : Span (matchRows l6 move6_2) 16576 16640 := Span.check (by decide +kernel)
private theorem r6_2_16640 : Span (matchRows l6 move6_2) 16640 16704 := Span.check (by decide +kernel)
private theorem r6_2_16704 : Span (matchRows l6 move6_2) 16704 16768 := Span.check (by decide +kernel)
private theorem r6_2_16768 : Span (matchRows l6 move6_2) 16768 16832 := Span.check (by decide +kernel)
private theorem r6_2_16832 : Span (matchRows l6 move6_2) 16832 16896 := Span.check (by decide +kernel)
private theorem r6_2_16896 : Span (matchRows l6 move6_2) 16896 16960 := Span.check (by decide +kernel)
private theorem r6_2_16960 : Span (matchRows l6 move6_2) 16960 17024 := Span.check (by decide +kernel)
private theorem r6_2_17024 : Span (matchRows l6 move6_2) 17024 17088 := Span.check (by decide +kernel)
private theorem r6_2_17088 : Span (matchRows l6 move6_2) 17088 17152 := Span.check (by decide +kernel)
private theorem r6_2_17152 : Span (matchRows l6 move6_2) 17152 17216 := Span.check (by decide +kernel)
private theorem r6_2_17216 : Span (matchRows l6 move6_2) 17216 17280 := Span.check (by decide +kernel)
private theorem r6_2_17280 : Span (matchRows l6 move6_2) 17280 17344 := Span.check (by decide +kernel)
private theorem r6_2_17344 : Span (matchRows l6 move6_2) 17344 17408 := Span.check (by decide +kernel)
private theorem r6_2_17408 : Span (matchRows l6 move6_2) 17408 17472 := Span.check (by decide +kernel)
private theorem r6_2_17472 : Span (matchRows l6 move6_2) 17472 17536 := Span.check (by decide +kernel)
private theorem r6_2_17536 : Span (matchRows l6 move6_2) 17536 17600 := Span.check (by decide +kernel)
private theorem r6_2_17600 : Span (matchRows l6 move6_2) 17600 17664 := Span.check (by decide +kernel)
private theorem r6_2_17664 : Span (matchRows l6 move6_2) 17664 17728 := Span.check (by decide +kernel)
private theorem r6_2_17728 : Span (matchRows l6 move6_2) 17728 17792 := Span.check (by decide +kernel)
private theorem r6_2_17792 : Span (matchRows l6 move6_2) 17792 17856 := Span.check (by decide +kernel)
private theorem r6_2_17856 : Span (matchRows l6 move6_2) 17856 17920 := Span.check (by decide +kernel)
private theorem r6_2_17920 : Span (matchRows l6 move6_2) 17920 17984 := Span.check (by decide +kernel)
private theorem r6_2_17984 : Span (matchRows l6 move6_2) 17984 18048 := Span.check (by decide +kernel)
private theorem r6_2_18048 : Span (matchRows l6 move6_2) 18048 18112 := Span.check (by decide +kernel)
private theorem r6_2_18112 : Span (matchRows l6 move6_2) 18112 18176 := Span.check (by decide +kernel)
private theorem r6_2_18176 : Span (matchRows l6 move6_2) 18176 18240 := Span.check (by decide +kernel)
private theorem r6_2_18240 : Span (matchRows l6 move6_2) 18240 18304 := Span.check (by decide +kernel)
private theorem r6_2_18304 : Span (matchRows l6 move6_2) 18304 18368 := Span.check (by decide +kernel)
private theorem r6_2_18368 : Span (matchRows l6 move6_2) 18368 18432 := Span.check (by decide +kernel)
private theorem r6_2_18432 : Span (matchRows l6 move6_2) 18432 18496 := Span.check (by decide +kernel)
private theorem r6_2_18496 : Span (matchRows l6 move6_2) 18496 18560 := Span.check (by decide +kernel)
private theorem r6_2_18560 : Span (matchRows l6 move6_2) 18560 18624 := Span.check (by decide +kernel)
private theorem r6_2_18624 : Span (matchRows l6 move6_2) 18624 18688 := Span.check (by decide +kernel)
private theorem r6_2_18688 : Span (matchRows l6 move6_2) 18688 18752 := Span.check (by decide +kernel)
private theorem r6_2_18752 : Span (matchRows l6 move6_2) 18752 18816 := Span.check (by decide +kernel)
private theorem r6_2_18816 : Span (matchRows l6 move6_2) 18816 18880 := Span.check (by decide +kernel)
private theorem r6_2_18880 : Span (matchRows l6 move6_2) 18880 18944 := Span.check (by decide +kernel)
private theorem r6_2_18944 : Span (matchRows l6 move6_2) 18944 19008 := Span.check (by decide +kernel)
private theorem r6_2_19008 : Span (matchRows l6 move6_2) 19008 19072 := Span.check (by decide +kernel)
private theorem r6_2_19072 : Span (matchRows l6 move6_2) 19072 19136 := Span.check (by decide +kernel)
private theorem r6_2_19136 : Span (matchRows l6 move6_2) 19136 19200 := Span.check (by decide +kernel)
private theorem r6_2_19200 : Span (matchRows l6 move6_2) 19200 19264 := Span.check (by decide +kernel)
private theorem r6_2_19264 : Span (matchRows l6 move6_2) 19264 19328 := Span.check (by decide +kernel)
private theorem r6_2_19328 : Span (matchRows l6 move6_2) 19328 19392 := Span.check (by decide +kernel)
private theorem r6_2_19392 : Span (matchRows l6 move6_2) 19392 19456 := Span.check (by decide +kernel)
private theorem r6_2_19456 : Span (matchRows l6 move6_2) 19456 19520 := Span.check (by decide +kernel)
private theorem r6_2_19520 : Span (matchRows l6 move6_2) 19520 19584 := Span.check (by decide +kernel)
private theorem r6_2_19584 : Span (matchRows l6 move6_2) 19584 19648 := Span.check (by decide +kernel)
private theorem r6_2_19648 : Span (matchRows l6 move6_2) 19648 19712 := Span.check (by decide +kernel)
private theorem r6_2_19712 : Span (matchRows l6 move6_2) 19712 19776 := Span.check (by decide +kernel)
private theorem r6_2_19776 : Span (matchRows l6 move6_2) 19776 19840 := Span.check (by decide +kernel)
private theorem r6_2_19840 : Span (matchRows l6 move6_2) 19840 19904 := Span.check (by decide +kernel)
private theorem r6_2_19904 : Span (matchRows l6 move6_2) 19904 19968 := Span.check (by decide +kernel)
private theorem r6_2_19968 : Span (matchRows l6 move6_2) 19968 20032 := Span.check (by decide +kernel)
private theorem r6_2_20032 : Span (matchRows l6 move6_2) 20032 20096 := Span.check (by decide +kernel)
private theorem r6_2_20096 : Span (matchRows l6 move6_2) 20096 20160 := Span.check (by decide +kernel)
private theorem r6_2_20160 : Span (matchRows l6 move6_2) 20160 20224 := Span.check (by decide +kernel)
private theorem r6_2_20224 : Span (matchRows l6 move6_2) 20224 20288 := Span.check (by decide +kernel)
private theorem r6_2_20288 : Span (matchRows l6 move6_2) 20288 20352 := Span.check (by decide +kernel)
private theorem r6_2_20352 : Span (matchRows l6 move6_2) 20352 20416 := Span.check (by decide +kernel)
private theorem r6_2_20416 : Span (matchRows l6 move6_2) 20416 20480 := Span.check (by decide +kernel)
private theorem r6_2_20480 : Span (matchRows l6 move6_2) 20480 20544 := Span.check (by decide +kernel)
private theorem r6_2_20544 : Span (matchRows l6 move6_2) 20544 20608 := Span.check (by decide +kernel)
private theorem r6_2_20608 : Span (matchRows l6 move6_2) 20608 20672 := Span.check (by decide +kernel)
private theorem r6_2_20672 : Span (matchRows l6 move6_2) 20672 20736 := Span.check (by decide +kernel)
private theorem r6_2_20736 : Span (matchRows l6 move6_2) 20736 20800 := Span.check (by decide +kernel)
private theorem r6_2_20800 : Span (matchRows l6 move6_2) 20800 20864 := Span.check (by decide +kernel)
private theorem r6_2_20864 : Span (matchRows l6 move6_2) 20864 20928 := Span.check (by decide +kernel)
private theorem r6_2_20928 : Span (matchRows l6 move6_2) 20928 20992 := Span.check (by decide +kernel)
private theorem r6_2_20992 : Span (matchRows l6 move6_2) 20992 21056 := Span.check (by decide +kernel)
private theorem r6_2_21056 : Span (matchRows l6 move6_2) 21056 21120 := Span.check (by decide +kernel)
private theorem r6_2_21120 : Span (matchRows l6 move6_2) 21120 21184 := Span.check (by decide +kernel)
private theorem r6_2_21184 : Span (matchRows l6 move6_2) 21184 21248 := Span.check (by decide +kernel)
private theorem r6_2_21248 : Span (matchRows l6 move6_2) 21248 21312 := Span.check (by decide +kernel)
private theorem r6_2_21312 : Span (matchRows l6 move6_2) 21312 21376 := Span.check (by decide +kernel)
private theorem r6_2_21376 : Span (matchRows l6 move6_2) 21376 21440 := Span.check (by decide +kernel)
private theorem r6_2_21440 : Span (matchRows l6 move6_2) 21440 21504 := Span.check (by decide +kernel)
private theorem r6_2_21504 : Span (matchRows l6 move6_2) 21504 21568 := Span.check (by decide +kernel)
private theorem r6_2_21568 : Span (matchRows l6 move6_2) 21568 21632 := Span.check (by decide +kernel)
private theorem r6_2_21632 : Span (matchRows l6 move6_2) 21632 21696 := Span.check (by decide +kernel)
private theorem r6_2_21696 : Span (matchRows l6 move6_2) 21696 21760 := Span.check (by decide +kernel)
private theorem r6_2_21760 : Span (matchRows l6 move6_2) 21760 21824 := Span.check (by decide +kernel)
private theorem r6_2_21824 : Span (matchRows l6 move6_2) 21824 21888 := Span.check (by decide +kernel)
private theorem r6_2_21888 : Span (matchRows l6 move6_2) 21888 21952 := Span.check (by decide +kernel)
private theorem r6_2_21952 : Span (matchRows l6 move6_2) 21952 22016 := Span.check (by decide +kernel)
private theorem r6_2_22016 : Span (matchRows l6 move6_2) 22016 22080 := Span.check (by decide +kernel)
private theorem r6_2_22080 : Span (matchRows l6 move6_2) 22080 22144 := Span.check (by decide +kernel)
private theorem r6_2_22144 : Span (matchRows l6 move6_2) 22144 22208 := Span.check (by decide +kernel)
private theorem r6_2_22208 : Span (matchRows l6 move6_2) 22208 22272 := Span.check (by decide +kernel)
private theorem r6_2_22272 : Span (matchRows l6 move6_2) 22272 22336 := Span.check (by decide +kernel)
private theorem r6_2_22336 : Span (matchRows l6 move6_2) 22336 22400 := Span.check (by decide +kernel)
private theorem r6_2_22400 : Span (matchRows l6 move6_2) 22400 22464 := Span.check (by decide +kernel)
private theorem r6_2_22464 : Span (matchRows l6 move6_2) 22464 22528 := Span.check (by decide +kernel)
private theorem r6_2_22528 : Span (matchRows l6 move6_2) 22528 22592 := Span.check (by decide +kernel)
private theorem r6_2_22592 : Span (matchRows l6 move6_2) 22592 22656 := Span.check (by decide +kernel)
private theorem r6_2_22656 : Span (matchRows l6 move6_2) 22656 22720 := Span.check (by decide +kernel)
private theorem r6_2_22720 : Span (matchRows l6 move6_2) 22720 22784 := Span.check (by decide +kernel)
private theorem r6_2_22784 : Span (matchRows l6 move6_2) 22784 22848 := Span.check (by decide +kernel)
private theorem r6_2_22848 : Span (matchRows l6 move6_2) 22848 22912 := Span.check (by decide +kernel)
private theorem r6_2_22912 : Span (matchRows l6 move6_2) 22912 22976 := Span.check (by decide +kernel)
private theorem r6_2_22976 : Span (matchRows l6 move6_2) 22976 23040 := Span.check (by decide +kernel)
private theorem r6_2_23040 : Span (matchRows l6 move6_2) 23040 23104 := Span.check (by decide +kernel)
private theorem r6_2_23104 : Span (matchRows l6 move6_2) 23104 23168 := Span.check (by decide +kernel)
private theorem r6_2_23168 : Span (matchRows l6 move6_2) 23168 23232 := Span.check (by decide +kernel)
private theorem r6_2_23232 : Span (matchRows l6 move6_2) 23232 23296 := Span.check (by decide +kernel)
private theorem r6_2_23296 : Span (matchRows l6 move6_2) 23296 23360 := Span.check (by decide +kernel)
private theorem r6_2_23360 : Span (matchRows l6 move6_2) 23360 23424 := Span.check (by decide +kernel)
private theorem r6_2_23424 : Span (matchRows l6 move6_2) 23424 23488 := Span.check (by decide +kernel)
private theorem r6_2_23488 : Span (matchRows l6 move6_2) 23488 23552 := Span.check (by decide +kernel)
private theorem r6_2_23552 : Span (matchRows l6 move6_2) 23552 23616 := Span.check (by decide +kernel)
private theorem r6_2_23616 : Span (matchRows l6 move6_2) 23616 23680 := Span.check (by decide +kernel)
private theorem r6_2_23680 : Span (matchRows l6 move6_2) 23680 23744 := Span.check (by decide +kernel)
private theorem r6_2_23744 : Span (matchRows l6 move6_2) 23744 23808 := Span.check (by decide +kernel)
private theorem r6_2_23808 : Span (matchRows l6 move6_2) 23808 23872 := Span.check (by decide +kernel)
private theorem r6_2_23872 : Span (matchRows l6 move6_2) 23872 23936 := Span.check (by decide +kernel)
private theorem r6_2_23936 : Span (matchRows l6 move6_2) 23936 24000 := Span.check (by decide +kernel)
private theorem r6_2_24000 : Span (matchRows l6 move6_2) 24000 24064 := Span.check (by decide +kernel)
private theorem r6_2_24064 : Span (matchRows l6 move6_2) 24064 24128 := Span.check (by decide +kernel)
private theorem r6_2_24128 : Span (matchRows l6 move6_2) 24128 24192 := Span.check (by decide +kernel)
private theorem r6_2_24192 : Span (matchRows l6 move6_2) 24192 24256 := Span.check (by decide +kernel)
private theorem r6_2_24256 : Span (matchRows l6 move6_2) 24256 24320 := Span.check (by decide +kernel)
private theorem r6_2_24320 : Span (matchRows l6 move6_2) 24320 24384 := Span.check (by decide +kernel)
private theorem r6_2_24384 : Span (matchRows l6 move6_2) 24384 24448 := Span.check (by decide +kernel)
private theorem r6_2_24448 : Span (matchRows l6 move6_2) 24448 24512 := Span.check (by decide +kernel)
private theorem r6_2_24512 : Span (matchRows l6 move6_2) 24512 24576 := Span.check (by decide +kernel)
private theorem r6_2_24576 : Span (matchRows l6 move6_2) 24576 24640 := Span.check (by decide +kernel)
private theorem r6_2_24640 : Span (matchRows l6 move6_2) 24640 24704 := Span.check (by decide +kernel)
private theorem r6_2_24704 : Span (matchRows l6 move6_2) 24704 24768 := Span.check (by decide +kernel)
private theorem r6_2_24768 : Span (matchRows l6 move6_2) 24768 24832 := Span.check (by decide +kernel)
private theorem r6_2_24832 : Span (matchRows l6 move6_2) 24832 24896 := Span.check (by decide +kernel)
private theorem r6_2_24896 : Span (matchRows l6 move6_2) 24896 24960 := Span.check (by decide +kernel)
private theorem r6_2_24960 : Span (matchRows l6 move6_2) 24960 25024 := Span.check (by decide +kernel)
private theorem r6_2_25024 : Span (matchRows l6 move6_2) 25024 25088 := Span.check (by decide +kernel)
private theorem r6_2_25088 : Span (matchRows l6 move6_2) 25088 25152 := Span.check (by decide +kernel)
private theorem r6_2_25152 : Span (matchRows l6 move6_2) 25152 25216 := Span.check (by decide +kernel)
private theorem r6_2_25216 : Span (matchRows l6 move6_2) 25216 25280 := Span.check (by decide +kernel)
private theorem r6_2_25280 : Span (matchRows l6 move6_2) 25280 25344 := Span.check (by decide +kernel)
private theorem r6_2_25344 : Span (matchRows l6 move6_2) 25344 25408 := Span.check (by decide +kernel)
private theorem r6_2_25408 : Span (matchRows l6 move6_2) 25408 25472 := Span.check (by decide +kernel)
private theorem r6_2_25472 : Span (matchRows l6 move6_2) 25472 25536 := Span.check (by decide +kernel)
private theorem r6_2_25536 : Span (matchRows l6 move6_2) 25536 25600 := Span.check (by decide +kernel)
private theorem r6_2_25600 : Span (matchRows l6 move6_2) 25600 25664 := Span.check (by decide +kernel)
private theorem r6_2_25664 : Span (matchRows l6 move6_2) 25664 25728 := Span.check (by decide +kernel)
private theorem r6_2_25728 : Span (matchRows l6 move6_2) 25728 25792 := Span.check (by decide +kernel)
private theorem r6_2_25792 : Span (matchRows l6 move6_2) 25792 25856 := Span.check (by decide +kernel)
private theorem r6_2_25856 : Span (matchRows l6 move6_2) 25856 25920 := Span.check (by decide +kernel)
private theorem r6_2_25920 : Span (matchRows l6 move6_2) 25920 25984 := Span.check (by decide +kernel)
private theorem r6_2_25984 : Span (matchRows l6 move6_2) 25984 26048 := Span.check (by decide +kernel)
private theorem r6_2_26048 : Span (matchRows l6 move6_2) 26048 26112 := Span.check (by decide +kernel)
private theorem r6_2_26112 : Span (matchRows l6 move6_2) 26112 26176 := Span.check (by decide +kernel)
private theorem r6_2_26176 : Span (matchRows l6 move6_2) 26176 26240 := Span.check (by decide +kernel)
private theorem r6_2_26240 : Span (matchRows l6 move6_2) 26240 26304 := Span.check (by decide +kernel)
private theorem r6_2_26304 : Span (matchRows l6 move6_2) 26304 26368 := Span.check (by decide +kernel)
private theorem r6_2_26368 : Span (matchRows l6 move6_2) 26368 26432 := Span.check (by decide +kernel)
private theorem r6_2_26432 : Span (matchRows l6 move6_2) 26432 26496 := Span.check (by decide +kernel)
private theorem r6_2_26496 : Span (matchRows l6 move6_2) 26496 26560 := Span.check (by decide +kernel)
private theorem r6_2_26560 : Span (matchRows l6 move6_2) 26560 26624 := Span.check (by decide +kernel)
private theorem r6_2_26624 : Span (matchRows l6 move6_2) 26624 26688 := Span.check (by decide +kernel)
private theorem r6_2_26688 : Span (matchRows l6 move6_2) 26688 26752 := Span.check (by decide +kernel)
private theorem r6_2_26752 : Span (matchRows l6 move6_2) 26752 26816 := Span.check (by decide +kernel)
private theorem r6_2_26816 : Span (matchRows l6 move6_2) 26816 26880 := Span.check (by decide +kernel)
private theorem r6_2_26880 : Span (matchRows l6 move6_2) 26880 26944 := Span.check (by decide +kernel)
private theorem r6_2_26944 : Span (matchRows l6 move6_2) 26944 27008 := Span.check (by decide +kernel)
private theorem r6_2_27008 : Span (matchRows l6 move6_2) 27008 27072 := Span.check (by decide +kernel)
private theorem r6_2_27072 : Span (matchRows l6 move6_2) 27072 27136 := Span.check (by decide +kernel)
private theorem r6_2_27136 : Span (matchRows l6 move6_2) 27136 27200 := Span.check (by decide +kernel)
private theorem r6_2_27200 : Span (matchRows l6 move6_2) 27200 27264 := Span.check (by decide +kernel)
private theorem r6_2_27264 : Span (matchRows l6 move6_2) 27264 27328 := Span.check (by decide +kernel)
private theorem r6_2_27328 : Span (matchRows l6 move6_2) 27328 27392 := Span.check (by decide +kernel)
private theorem r6_2_27392 : Span (matchRows l6 move6_2) 27392 27456 := Span.check (by decide +kernel)
private theorem r6_2_27456 : Span (matchRows l6 move6_2) 27456 27520 := Span.check (by decide +kernel)
private theorem r6_2_27520 : Span (matchRows l6 move6_2) 27520 27584 := Span.check (by decide +kernel)
private theorem r6_2_27584 : Span (matchRows l6 move6_2) 27584 27648 := Span.check (by decide +kernel)
private theorem r6_2_27648 : Span (matchRows l6 move6_2) 27648 27712 := Span.check (by decide +kernel)
private theorem r6_2_27712 : Span (matchRows l6 move6_2) 27712 27776 := Span.check (by decide +kernel)
private theorem r6_2_27776 : Span (matchRows l6 move6_2) 27776 27840 := Span.check (by decide +kernel)
private theorem r6_2_27840 : Span (matchRows l6 move6_2) 27840 27904 := Span.check (by decide +kernel)
private theorem r6_2_27904 : Span (matchRows l6 move6_2) 27904 27968 := Span.check (by decide +kernel)
private theorem r6_2_27968 : Span (matchRows l6 move6_2) 27968 28032 := Span.check (by decide +kernel)
private theorem r6_2_28032 : Span (matchRows l6 move6_2) 28032 28096 := Span.check (by decide +kernel)
private theorem r6_2_28096 : Span (matchRows l6 move6_2) 28096 28160 := Span.check (by decide +kernel)
private theorem r6_2_28160 : Span (matchRows l6 move6_2) 28160 28224 := Span.check (by decide +kernel)
private theorem r6_2_28224 : Span (matchRows l6 move6_2) 28224 28288 := Span.check (by decide +kernel)
private theorem r6_2_28288 : Span (matchRows l6 move6_2) 28288 28352 := Span.check (by decide +kernel)
private theorem r6_2_28352 : Span (matchRows l6 move6_2) 28352 28416 := Span.check (by decide +kernel)
private theorem r6_2_28416 : Span (matchRows l6 move6_2) 28416 28480 := Span.check (by decide +kernel)
private theorem r6_2_28480 : Span (matchRows l6 move6_2) 28480 28544 := Span.check (by decide +kernel)
private theorem r6_2_28544 : Span (matchRows l6 move6_2) 28544 28608 := Span.check (by decide +kernel)
private theorem r6_2_28608 : Span (matchRows l6 move6_2) 28608 28672 := Span.check (by decide +kernel)
private theorem r6_2_28672 : Span (matchRows l6 move6_2) 28672 28736 := Span.check (by decide +kernel)
private theorem r6_2_28736 : Span (matchRows l6 move6_2) 28736 28800 := Span.check (by decide +kernel)
private theorem r6_2_28800 : Span (matchRows l6 move6_2) 28800 28864 := Span.check (by decide +kernel)
private theorem r6_2_28864 : Span (matchRows l6 move6_2) 28864 28928 := Span.check (by decide +kernel)
private theorem r6_2_28928 : Span (matchRows l6 move6_2) 28928 28992 := Span.check (by decide +kernel)
private theorem r6_2_28992 : Span (matchRows l6 move6_2) 28992 29056 := Span.check (by decide +kernel)
private theorem r6_2_29056 : Span (matchRows l6 move6_2) 29056 29120 := Span.check (by decide +kernel)
private theorem r6_2_29120 : Span (matchRows l6 move6_2) 29120 29184 := Span.check (by decide +kernel)
private theorem r6_2_29184 : Span (matchRows l6 move6_2) 29184 29248 := Span.check (by decide +kernel)
private theorem r6_2_29248 : Span (matchRows l6 move6_2) 29248 29312 := Span.check (by decide +kernel)
private theorem r6_2_29312 : Span (matchRows l6 move6_2) 29312 29376 := Span.check (by decide +kernel)
private theorem r6_2_29376 : Span (matchRows l6 move6_2) 29376 29440 := Span.check (by decide +kernel)
private theorem r6_2_29440 : Span (matchRows l6 move6_2) 29440 29504 := Span.check (by decide +kernel)
private theorem r6_2_29504 : Span (matchRows l6 move6_2) 29504 29568 := Span.check (by decide +kernel)
private theorem r6_2_29568 : Span (matchRows l6 move6_2) 29568 29632 := Span.check (by decide +kernel)
private theorem r6_2_29632 : Span (matchRows l6 move6_2) 29632 29696 := Span.check (by decide +kernel)
private theorem r6_2_29696 : Span (matchRows l6 move6_2) 29696 29760 := Span.check (by decide +kernel)
private theorem r6_2_29760 : Span (matchRows l6 move6_2) 29760 29824 := Span.check (by decide +kernel)
private theorem r6_2_29824 : Span (matchRows l6 move6_2) 29824 29888 := Span.check (by decide +kernel)
private theorem r6_2_29888 : Span (matchRows l6 move6_2) 29888 29952 := Span.check (by decide +kernel)
private theorem r6_2_29952 : Span (matchRows l6 move6_2) 29952 30016 := Span.check (by decide +kernel)
private theorem r6_2_30016 : Span (matchRows l6 move6_2) 30016 30080 := Span.check (by decide +kernel)
private theorem r6_2_30080 : Span (matchRows l6 move6_2) 30080 30144 := Span.check (by decide +kernel)
private theorem r6_2_30144 : Span (matchRows l6 move6_2) 30144 30208 := Span.check (by decide +kernel)
private theorem r6_2_30208 : Span (matchRows l6 move6_2) 30208 30272 := Span.check (by decide +kernel)
private theorem r6_2_30272 : Span (matchRows l6 move6_2) 30272 30336 := Span.check (by decide +kernel)
private theorem r6_2_30336 : Span (matchRows l6 move6_2) 30336 30400 := Span.check (by decide +kernel)
private theorem r6_2_30400 : Span (matchRows l6 move6_2) 30400 30464 := Span.check (by decide +kernel)
private theorem r6_2_30464 : Span (matchRows l6 move6_2) 30464 30528 := Span.check (by decide +kernel)
private theorem r6_2_30528 : Span (matchRows l6 move6_2) 30528 30592 := Span.check (by decide +kernel)
private theorem r6_2_30592 : Span (matchRows l6 move6_2) 30592 30656 := Span.check (by decide +kernel)
private theorem r6_2_30656 : Span (matchRows l6 move6_2) 30656 30720 := Span.check (by decide +kernel)
private theorem r6_2_30720 : Span (matchRows l6 move6_2) 30720 30784 := Span.check (by decide +kernel)
private theorem r6_2_30784 : Span (matchRows l6 move6_2) 30784 30848 := Span.check (by decide +kernel)
private theorem r6_2_30848 : Span (matchRows l6 move6_2) 30848 30912 := Span.check (by decide +kernel)
private theorem r6_2_30912 : Span (matchRows l6 move6_2) 30912 30976 := Span.check (by decide +kernel)
private theorem r6_2_30976 : Span (matchRows l6 move6_2) 30976 31040 := Span.check (by decide +kernel)
private theorem r6_2_31040 : Span (matchRows l6 move6_2) 31040 31104 := Span.check (by decide +kernel)
private theorem r6_2_31104 : Span (matchRows l6 move6_2) 31104 31168 := Span.check (by decide +kernel)
private theorem r6_2_31168 : Span (matchRows l6 move6_2) 31168 31232 := Span.check (by decide +kernel)
private theorem r6_2_31232 : Span (matchRows l6 move6_2) 31232 31296 := Span.check (by decide +kernel)
private theorem r6_2_31296 : Span (matchRows l6 move6_2) 31296 31360 := Span.check (by decide +kernel)
private theorem r6_2_31360 : Span (matchRows l6 move6_2) 31360 31424 := Span.check (by decide +kernel)
private theorem r6_2_31424 : Span (matchRows l6 move6_2) 31424 31488 := Span.check (by decide +kernel)
private theorem r6_2_31488 : Span (matchRows l6 move6_2) 31488 31552 := Span.check (by decide +kernel)
private theorem r6_2_31552 : Span (matchRows l6 move6_2) 31552 31616 := Span.check (by decide +kernel)
private theorem r6_2_31616 : Span (matchRows l6 move6_2) 31616 31680 := Span.check (by decide +kernel)
private theorem r6_2_31680 : Span (matchRows l6 move6_2) 31680 31744 := Span.check (by decide +kernel)
private theorem r6_2_31744 : Span (matchRows l6 move6_2) 31744 31808 := Span.check (by decide +kernel)
private theorem r6_2_31808 : Span (matchRows l6 move6_2) 31808 31872 := Span.check (by decide +kernel)
private theorem r6_2_31872 : Span (matchRows l6 move6_2) 31872 31936 := Span.check (by decide +kernel)
private theorem r6_2_31936 : Span (matchRows l6 move6_2) 31936 32000 := Span.check (by decide +kernel)
private theorem r6_2_32000 : Span (matchRows l6 move6_2) 32000 32064 := Span.check (by decide +kernel)
private theorem r6_2_32064 : Span (matchRows l6 move6_2) 32064 32128 := Span.check (by decide +kernel)
private theorem r6_2_32128 : Span (matchRows l6 move6_2) 32128 32192 := Span.check (by decide +kernel)
private theorem r6_2_32192 : Span (matchRows l6 move6_2) 32192 32256 := Span.check (by decide +kernel)
private theorem r6_2_32256 : Span (matchRows l6 move6_2) 32256 32320 := Span.check (by decide +kernel)
private theorem r6_2_32320 : Span (matchRows l6 move6_2) 32320 32384 := Span.check (by decide +kernel)
private theorem r6_2_32384 : Span (matchRows l6 move6_2) 32384 32448 := Span.check (by decide +kernel)
private theorem r6_2_32448 : Span (matchRows l6 move6_2) 32448 32512 := Span.check (by decide +kernel)
private theorem r6_2_32512 : Span (matchRows l6 move6_2) 32512 32528 := Span.check (by decide +kernel)
private theorem r6_2_32528 : Span (matchRows l6 move6_2) 32528 32544 := Span.check (by decide +kernel)
private theorem r6_2_32544 : Span (matchRows l6 move6_2) 32544 32560 := Span.check (by decide +kernel)
private theorem r6_2_32560 : Span (matchRows l6 move6_2) 32560 32576 := Span.check (by decide +kernel)
private theorem r6_2_32576 : Span (matchRows l6 move6_2) 32576 32592 := Span.check (by decide +kernel)
private theorem r6_2_32592 : Span (matchRows l6 move6_2) 32592 32608 := Span.check (by decide +kernel)
private theorem r6_2_32608 : Span (matchRows l6 move6_2) 32608 32624 := Span.check (by decide +kernel)
private theorem r6_2_32624 : Span (matchRows l6 move6_2) 32624 32640 := Span.check (by decide +kernel)
private theorem r6_2_32640 : Span (matchRows l6 move6_2) 32640 32656 := Span.check (by decide +kernel)
private theorem r6_2_32656 : Span (matchRows l6 move6_2) 32656 32672 := Span.check (by decide +kernel)
private theorem r6_2_32672 : Span (matchRows l6 move6_2) 32672 32688 := Span.check (by decide +kernel)
private theorem r6_2_32688 : Span (matchRows l6 move6_2) 32688 32704 := Span.check (by decide +kernel)
private theorem r6_2_32704 : Span (matchRows l6 move6_2) 32704 32720 := Span.check (by decide +kernel)
private theorem r6_2_32720 : Span (matchRows l6 move6_2) 32720 32736 := Span.check (by decide +kernel)
private theorem r6_2_32736 : Span (matchRows l6 move6_2) 32736 32752 := Span.check (by decide +kernel)
private theorem r6_2_32752 : Span (matchRows l6 move6_2) 32752 32768 := Span.check (by decide +kernel)

private theorem rows6_2 : Span (matchRows l6 move6_2) 0 32768 :=
  (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_0
    r6_2_16)
    (Span.join
    r6_2_32
    r6_2_48))
    (Span.join
    (Span.join
    r6_2_64
    r6_2_80)
    (Span.join
    r6_2_96
    r6_2_112)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_128
    r6_2_144)
    (Span.join
    r6_2_160
    r6_2_176))
    (Span.join
    (Span.join
    r6_2_192
    r6_2_208)
    (Span.join
    r6_2_224
    r6_2_240))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_256
    r6_2_320)
    (Span.join
    r6_2_384
    r6_2_448))
    (Span.join
    (Span.join
    r6_2_512
    r6_2_576)
    (Span.join
    r6_2_640
    r6_2_704)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_768
    r6_2_832)
    (Span.join
    r6_2_896
    r6_2_960))
    (Span.join
    (Span.join
    r6_2_1024
    r6_2_1088)
    (Span.join
    r6_2_1152
    (Span.join
    r6_2_1216
    r6_2_1280))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_1344
    r6_2_1408)
    (Span.join
    r6_2_1472
    r6_2_1536))
    (Span.join
    (Span.join
    r6_2_1600
    r6_2_1664)
    (Span.join
    r6_2_1728
    r6_2_1792)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_1856
    r6_2_1920)
    (Span.join
    r6_2_1984
    r6_2_2048))
    (Span.join
    (Span.join
    r6_2_2112
    r6_2_2176)
    (Span.join
    r6_2_2240
    (Span.join
    r6_2_2304
    r6_2_2368)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_2432
    r6_2_2496)
    (Span.join
    r6_2_2560
    r6_2_2624))
    (Span.join
    (Span.join
    r6_2_2688
    r6_2_2752)
    (Span.join
    r6_2_2816
    r6_2_2880)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_2944
    r6_2_3008)
    (Span.join
    r6_2_3072
    r6_2_3136))
    (Span.join
    (Span.join
    r6_2_3200
    r6_2_3264)
    (Span.join
    r6_2_3328
    (Span.join
    r6_2_3392
    r6_2_3456)))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_3520
    r6_2_3584)
    (Span.join
    r6_2_3648
    r6_2_3712))
    (Span.join
    (Span.join
    r6_2_3776
    r6_2_3840)
    (Span.join
    r6_2_3904
    r6_2_3968)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_4032
    r6_2_4096)
    (Span.join
    r6_2_4160
    r6_2_4224))
    (Span.join
    (Span.join
    r6_2_4288
    r6_2_4352)
    (Span.join
    r6_2_4416
    r6_2_4480))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_4544
    r6_2_4608)
    (Span.join
    r6_2_4672
    r6_2_4736))
    (Span.join
    (Span.join
    r6_2_4800
    r6_2_4864)
    (Span.join
    r6_2_4928
    r6_2_4992)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_5056
    r6_2_5120)
    (Span.join
    r6_2_5184
    r6_2_5248))
    (Span.join
    (Span.join
    r6_2_5312
    r6_2_5376)
    (Span.join
    r6_2_5440
    (Span.join
    r6_2_5504
    r6_2_5568))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_5632
    r6_2_5696)
    (Span.join
    r6_2_5760
    r6_2_5824))
    (Span.join
    (Span.join
    r6_2_5888
    r6_2_5952)
    (Span.join
    r6_2_6016
    r6_2_6080)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_6144
    r6_2_6208)
    (Span.join
    r6_2_6272
    r6_2_6336))
    (Span.join
    (Span.join
    r6_2_6400
    r6_2_6464)
    (Span.join
    r6_2_6528
    (Span.join
    r6_2_6592
    r6_2_6656)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_6720
    r6_2_6784)
    (Span.join
    r6_2_6848
    r6_2_6912))
    (Span.join
    (Span.join
    r6_2_6976
    r6_2_7040)
    (Span.join
    r6_2_7104
    r6_2_7168)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_7232
    r6_2_7296)
    (Span.join
    r6_2_7360
    r6_2_7424))
    (Span.join
    (Span.join
    r6_2_7488
    r6_2_7552)
    (Span.join
    r6_2_7616
    (Span.join
    r6_2_7680
    r6_2_7744))))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_7808
    r6_2_7872)
    (Span.join
    r6_2_7936
    r6_2_8000))
    (Span.join
    (Span.join
    r6_2_8064
    r6_2_8128)
    (Span.join
    r6_2_8192
    r6_2_8256)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_8320
    r6_2_8384)
    (Span.join
    r6_2_8448
    r6_2_8512))
    (Span.join
    (Span.join
    r6_2_8576
    r6_2_8640)
    (Span.join
    r6_2_8704
    r6_2_8768))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_8832
    r6_2_8896)
    (Span.join
    r6_2_8960
    r6_2_9024))
    (Span.join
    (Span.join
    r6_2_9088
    r6_2_9152)
    (Span.join
    r6_2_9216
    r6_2_9280)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_9344
    r6_2_9408)
    (Span.join
    r6_2_9472
    r6_2_9536))
    (Span.join
    (Span.join
    r6_2_9600
    r6_2_9664)
    (Span.join
    r6_2_9728
    (Span.join
    r6_2_9792
    r6_2_9856))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_9920
    r6_2_9984)
    (Span.join
    r6_2_10048
    r6_2_10112))
    (Span.join
    (Span.join
    r6_2_10176
    r6_2_10240)
    (Span.join
    r6_2_10304
    r6_2_10368)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_10432
    r6_2_10496)
    (Span.join
    r6_2_10560
    r6_2_10624))
    (Span.join
    (Span.join
    r6_2_10688
    r6_2_10752)
    (Span.join
    r6_2_10816
    (Span.join
    r6_2_10880
    r6_2_10944)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_11008
    r6_2_11072)
    (Span.join
    r6_2_11136
    r6_2_11200))
    (Span.join
    (Span.join
    r6_2_11264
    r6_2_11328)
    (Span.join
    r6_2_11392
    r6_2_11456)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_11520
    r6_2_11584)
    (Span.join
    r6_2_11648
    r6_2_11712))
    (Span.join
    (Span.join
    r6_2_11776
    r6_2_11840)
    (Span.join
    r6_2_11904
    (Span.join
    r6_2_11968
    r6_2_12032)))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_12096
    r6_2_12160)
    (Span.join
    r6_2_12224
    r6_2_12288))
    (Span.join
    (Span.join
    r6_2_12352
    r6_2_12416)
    (Span.join
    r6_2_12480
    r6_2_12544)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_12608
    r6_2_12672)
    (Span.join
    r6_2_12736
    r6_2_12800))
    (Span.join
    (Span.join
    r6_2_12864
    r6_2_12928)
    (Span.join
    r6_2_12992
    r6_2_13056))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_13120
    r6_2_13184)
    (Span.join
    r6_2_13248
    r6_2_13312))
    (Span.join
    (Span.join
    r6_2_13376
    r6_2_13440)
    (Span.join
    r6_2_13504
    r6_2_13568)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_13632
    r6_2_13696)
    (Span.join
    r6_2_13760
    r6_2_13824))
    (Span.join
    (Span.join
    r6_2_13888
    r6_2_13952)
    (Span.join
    r6_2_14016
    (Span.join
    r6_2_14080
    r6_2_14144))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_14208
    r6_2_14272)
    (Span.join
    r6_2_14336
    r6_2_14400))
    (Span.join
    (Span.join
    r6_2_14464
    r6_2_14528)
    (Span.join
    r6_2_14592
    r6_2_14656)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_14720
    r6_2_14784)
    (Span.join
    r6_2_14848
    r6_2_14912))
    (Span.join
    (Span.join
    r6_2_14976
    r6_2_15040)
    (Span.join
    r6_2_15104
    (Span.join
    r6_2_15168
    r6_2_15232)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_15296
    r6_2_15360)
    (Span.join
    r6_2_15424
    r6_2_15488))
    (Span.join
    (Span.join
    r6_2_15552
    r6_2_15616)
    (Span.join
    r6_2_15680
    r6_2_15744)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_15808
    r6_2_15872)
    (Span.join
    r6_2_15936
    r6_2_16000))
    (Span.join
    (Span.join
    r6_2_16064
    r6_2_16128)
    (Span.join
    r6_2_16192
    (Span.join
    r6_2_16256
    r6_2_16320)))))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_16384
    r6_2_16448)
    (Span.join
    r6_2_16512
    r6_2_16576))
    (Span.join
    (Span.join
    r6_2_16640
    r6_2_16704)
    (Span.join
    r6_2_16768
    r6_2_16832)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_16896
    r6_2_16960)
    (Span.join
    r6_2_17024
    r6_2_17088))
    (Span.join
    (Span.join
    r6_2_17152
    r6_2_17216)
    (Span.join
    r6_2_17280
    r6_2_17344))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_17408
    r6_2_17472)
    (Span.join
    r6_2_17536
    r6_2_17600))
    (Span.join
    (Span.join
    r6_2_17664
    r6_2_17728)
    (Span.join
    r6_2_17792
    r6_2_17856)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_17920
    r6_2_17984)
    (Span.join
    r6_2_18048
    r6_2_18112))
    (Span.join
    (Span.join
    r6_2_18176
    r6_2_18240)
    (Span.join
    r6_2_18304
    (Span.join
    r6_2_18368
    r6_2_18432))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_18496
    r6_2_18560)
    (Span.join
    r6_2_18624
    r6_2_18688))
    (Span.join
    (Span.join
    r6_2_18752
    r6_2_18816)
    (Span.join
    r6_2_18880
    r6_2_18944)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_19008
    r6_2_19072)
    (Span.join
    r6_2_19136
    r6_2_19200))
    (Span.join
    (Span.join
    r6_2_19264
    r6_2_19328)
    (Span.join
    r6_2_19392
    (Span.join
    r6_2_19456
    r6_2_19520)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_19584
    r6_2_19648)
    (Span.join
    r6_2_19712
    r6_2_19776))
    (Span.join
    (Span.join
    r6_2_19840
    r6_2_19904)
    (Span.join
    r6_2_19968
    r6_2_20032)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_20096
    r6_2_20160)
    (Span.join
    r6_2_20224
    r6_2_20288))
    (Span.join
    (Span.join
    r6_2_20352
    r6_2_20416)
    (Span.join
    r6_2_20480
    (Span.join
    r6_2_20544
    r6_2_20608)))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_20672
    r6_2_20736)
    (Span.join
    r6_2_20800
    r6_2_20864))
    (Span.join
    (Span.join
    r6_2_20928
    r6_2_20992)
    (Span.join
    r6_2_21056
    r6_2_21120)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_21184
    r6_2_21248)
    (Span.join
    r6_2_21312
    r6_2_21376))
    (Span.join
    (Span.join
    r6_2_21440
    r6_2_21504)
    (Span.join
    r6_2_21568
    r6_2_21632))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_21696
    r6_2_21760)
    (Span.join
    r6_2_21824
    r6_2_21888))
    (Span.join
    (Span.join
    r6_2_21952
    r6_2_22016)
    (Span.join
    r6_2_22080
    r6_2_22144)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_22208
    r6_2_22272)
    (Span.join
    r6_2_22336
    r6_2_22400))
    (Span.join
    (Span.join
    r6_2_22464
    r6_2_22528)
    (Span.join
    r6_2_22592
    (Span.join
    r6_2_22656
    r6_2_22720))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_22784
    r6_2_22848)
    (Span.join
    r6_2_22912
    r6_2_22976))
    (Span.join
    (Span.join
    r6_2_23040
    r6_2_23104)
    (Span.join
    r6_2_23168
    r6_2_23232)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_23296
    r6_2_23360)
    (Span.join
    r6_2_23424
    r6_2_23488))
    (Span.join
    (Span.join
    r6_2_23552
    r6_2_23616)
    (Span.join
    r6_2_23680
    (Span.join
    r6_2_23744
    r6_2_23808)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_23872
    r6_2_23936)
    (Span.join
    r6_2_24000
    r6_2_24064))
    (Span.join
    (Span.join
    r6_2_24128
    r6_2_24192)
    (Span.join
    r6_2_24256
    r6_2_24320)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_24384
    r6_2_24448)
    (Span.join
    r6_2_24512
    r6_2_24576))
    (Span.join
    (Span.join
    r6_2_24640
    r6_2_24704)
    (Span.join
    r6_2_24768
    (Span.join
    r6_2_24832
    r6_2_24896))))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_24960
    r6_2_25024)
    (Span.join
    r6_2_25088
    r6_2_25152))
    (Span.join
    (Span.join
    r6_2_25216
    r6_2_25280)
    (Span.join
    r6_2_25344
    r6_2_25408)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_25472
    r6_2_25536)
    (Span.join
    r6_2_25600
    r6_2_25664))
    (Span.join
    (Span.join
    r6_2_25728
    r6_2_25792)
    (Span.join
    r6_2_25856
    r6_2_25920))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_25984
    r6_2_26048)
    (Span.join
    r6_2_26112
    r6_2_26176))
    (Span.join
    (Span.join
    r6_2_26240
    r6_2_26304)
    (Span.join
    r6_2_26368
    r6_2_26432)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_26496
    r6_2_26560)
    (Span.join
    r6_2_26624
    r6_2_26688))
    (Span.join
    (Span.join
    r6_2_26752
    r6_2_26816)
    (Span.join
    r6_2_26880
    (Span.join
    r6_2_26944
    r6_2_27008))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_27072
    r6_2_27136)
    (Span.join
    r6_2_27200
    r6_2_27264))
    (Span.join
    (Span.join
    r6_2_27328
    r6_2_27392)
    (Span.join
    r6_2_27456
    r6_2_27520)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_27584
    r6_2_27648)
    (Span.join
    r6_2_27712
    r6_2_27776))
    (Span.join
    (Span.join
    r6_2_27840
    r6_2_27904)
    (Span.join
    r6_2_27968
    (Span.join
    r6_2_28032
    r6_2_28096)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_28160
    r6_2_28224)
    (Span.join
    r6_2_28288
    r6_2_28352))
    (Span.join
    (Span.join
    r6_2_28416
    r6_2_28480)
    (Span.join
    r6_2_28544
    r6_2_28608)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_28672
    r6_2_28736)
    (Span.join
    r6_2_28800
    r6_2_28864))
    (Span.join
    (Span.join
    r6_2_28928
    r6_2_28992)
    (Span.join
    r6_2_29056
    (Span.join
    r6_2_29120
    r6_2_29184)))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_29248
    r6_2_29312)
    (Span.join
    r6_2_29376
    r6_2_29440))
    (Span.join
    (Span.join
    r6_2_29504
    r6_2_29568)
    (Span.join
    r6_2_29632
    r6_2_29696)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_29760
    r6_2_29824)
    (Span.join
    r6_2_29888
    r6_2_29952))
    (Span.join
    (Span.join
    r6_2_30016
    r6_2_30080)
    (Span.join
    r6_2_30144
    r6_2_30208))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_30272
    r6_2_30336)
    (Span.join
    r6_2_30400
    r6_2_30464))
    (Span.join
    (Span.join
    r6_2_30528
    r6_2_30592)
    (Span.join
    r6_2_30656
    r6_2_30720)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_30784
    r6_2_30848)
    (Span.join
    r6_2_30912
    r6_2_30976))
    (Span.join
    (Span.join
    r6_2_31040
    r6_2_31104)
    (Span.join
    r6_2_31168
    (Span.join
    r6_2_31232
    r6_2_31296))))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_31360
    r6_2_31424)
    (Span.join
    r6_2_31488
    r6_2_31552))
    (Span.join
    (Span.join
    r6_2_31616
    r6_2_31680)
    (Span.join
    r6_2_31744
    r6_2_31808)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_31872
    r6_2_31936)
    (Span.join
    r6_2_32000
    r6_2_32064))
    (Span.join
    (Span.join
    r6_2_32128
    r6_2_32192)
    (Span.join
    r6_2_32256
    (Span.join
    r6_2_32320
    r6_2_32384)))))
    (Span.join
    (Span.join
    (Span.join
    (Span.join
    r6_2_32448
    r6_2_32512)
    (Span.join
    r6_2_32528
    r6_2_32544))
    (Span.join
    (Span.join
    r6_2_32560
    r6_2_32576)
    (Span.join
    r6_2_32592
    r6_2_32608)))
    (Span.join
    (Span.join
    (Span.join
    r6_2_32624
    r6_2_32640)
    (Span.join
    r6_2_32656
    r6_2_32672))
    (Span.join
    (Span.join
    r6_2_32688
    r6_2_32704)
    (Span.join
    r6_2_32720
    (Span.join
    r6_2_32736
    r6_2_32752))))))))))

theorem cov6_2 : Covariant l6 move6_2 :=
  transport (fun j hj => columns6_2 j (Nat.zero_le _) hj)
    (fun r hr => rows6_2 r (Nat.zero_le _) hr)

end RamseySeven.Lookup
