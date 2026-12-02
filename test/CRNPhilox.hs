module CRNPhilox (Counter, Key, philox4x32_10, pairedWord) where

import Data.Bits (shiftR, xor)
import Data.Word (Word32, Word64)

type Counter = (Word32, Word32, Word32, Word32)
type Key = (Word32, Word32)

-- Philox4x32-10: fixed-width integer arithmetic, explicit counter addressing.
philox4x32_10 :: Counter -> Key -> Counter
philox4x32_10 counter0 (keyA0, keyB0) = go 10 counter0 keyA0 keyB0
  where
    go :: Int -> Counter -> Word32 -> Word32 -> Counter
    go 0 counter _ _ = counter
    go rounds (c0, c1, c2, c3) keyA keyB =
      let (hi0, lo0) = mulHiLo 0xD2511F53 c0
          (hi1, lo1) = mulHiLo 0xCD9E8D57 c2
          next = (hi1 `xor` c1 `xor` keyA, lo1, hi0 `xor` c3 `xor` keyB, lo0)
      in go (rounds - 1) next (keyA + 0x9E3779B9) (keyB + 0xBB67AE85)

    mulHiLo :: Word32 -> Word32 -> (Word32, Word32)
    mulHiLo a b =
      let product64 = fromIntegral a * fromIntegral b :: Word64
      in (fromIntegral (product64 `shiftR` 32), fromIntegral product64)

-- Same key and logical counter yield the same word across paired variants.
pairedWord :: Key -> Counter -> Word32
pairedWord key counter =
  let (word, _, _, _) = philox4x32_10 counter key
  in word
