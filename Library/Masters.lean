module

public import Library.Arrays.BinarySearch.Master
public import Library.Arrays.Filter.Master
public import Library.Arrays.MaxSegmentSum.Master
public import Library.Arrays.Range.Master
public import Library.Arrays.Repeat.Master
public import Library.Arrays.Search.Master
public import Library.Arrays.Word.Master
public import Library.Combinatorics.DancingLinks.Master
public import Library.Combinatorics.NextPermutation.Master
public import Library.Graphs.Dijkstra.Master
public import Library.Graphs.TopologicalSort.Master
public import Library.Graphs.UnionFind.Master
public import Library.Graphs.WeightedUnionFind.Master
public import Library.HashTables.LinearProbing.Master
public import Library.Hashing.Crc.Bitwise.Master
public import Library.Hashing.Crc.Master
public import Library.Hashing.Hmac.Master
public import Library.Hashing.Sha256.Master
public import Library.Hashing.Sha3.Master
public import Library.Hashing.Sha512.Master
public import Library.Hashing.SipHash.Master
public import Library.Hashing.XxHash64.Master
public import Library.Lists.Word.Master
public import Library.Numerics.Arithmetic.BinaryGcd.Master
public import Library.Numerics.Arithmetic.CeilSqrt.Master
public import Library.Numerics.Arithmetic.Fma.Master
public import Library.Numerics.Arithmetic.Gcd.Master
public import Library.Numerics.Arithmetic.MillerRabin.Master
public import Library.Numerics.Arithmetic.ModInverse.Master
public import Library.Numerics.Arithmetic.PrimeFactors.Master
public import Library.Numerics.Arithmetic.Sieve.Master
public import Library.Numerics.Arithmetic.Uscale.Master
public import Library.Numerics.Bounds.Master
public import Library.Numerics.Decimal.Int64Text.Master
public import Library.Numerics.Decimal.ParseFloat.Master
public import Library.Numerics.Decimal.PrintFloat.Master
public import Library.Numerics.ErrorFree.Master
public import Library.Numerics.Filters.Cic.Master
public import Library.Numerics.Float64.Asin.Master
public import Library.Numerics.Float64.Asinh.Master
public import Library.Numerics.Float64.Atan.Master
public import Library.Numerics.Float64.Bessel.Master
public import Library.Numerics.Float64.Cbrt.Master
public import Library.Numerics.Float64.Erf.Master
public import Library.Numerics.Float64.Erfc.Master
public import Library.Numerics.Float64.Exp.Master
public import Library.Numerics.Float64.Exp2.Master
public import Library.Numerics.Float64.Hypot.Master
public import Library.Numerics.Float64.Lgamma.Master
public import Library.Numerics.Float64.Log.Master
public import Library.Numerics.Float64.Log10.Master
public import Library.Numerics.Float64.Log1p.Master
public import Library.Numerics.Float64.Log2.Master
public import Library.Numerics.Float64.LogSumExp.Master
public import Library.Numerics.Float64.Pow.Master
public import Library.Numerics.Float64.Remainder.Master
public import Library.Numerics.Float64.Rounding.Master
public import Library.Numerics.Float64.SinCos.Master
public import Library.Numerics.Float64.Sinh.Master
public import Library.Numerics.Float64.Sinpi.Master
public import Library.Numerics.Float64.Tan.Master
public import Library.Numerics.Float64.Tanh.Master
public import Library.Numerics.Float64.Tgamma.Master
public import Library.Numerics.Float64.Trig.Master
public import Library.Numerics.Fourier.Master
public import Library.Numerics.Interval.Master
public import Library.Numerics.Interval.Elementary.Master
public import Library.Numerics.Limiters.Minmod.Master
public import Library.Numerics.LinearAlgebra.Binary32.Master
public import Library.Numerics.LinearAlgebra.Float64.Master
public import Library.Numerics.MultiPrecision.Master
public import Library.Numerics.Polynomial.Master
public import Library.Numerics.Reductions.Float64.Master
public import Library.Numerics.Reductions.Word.Master
public import Library.Numerics.Statistics.Mean.Master
public import Library.Numerics.Statistics.SumSquares.Master
public import Library.Queues.BinaryHeap.Master
public import Library.Random.Lcg.Master
public import Library.Random.ParkMiller.Master
public import Library.Random.Sampling.Master
public import Library.Random.SplitMix64.Master
public import Library.Random.Xorshift.Master
public import Library.Regex.Master
public import Library.Sorting.Find.Master
public import Library.Sorting.FloatKeys.Master
public import Library.Sorting.Heapsort.Master
public import Library.Sorting.Insertion.Master
public import Library.Sorting.MergeSort.Master
public import Library.Sorting.Quicksort.Master
public import Library.Sorting.RadixSort.Master
public import Library.Sorting.Shellsort.Master
public import Library.Sorting.StraightInsertion.Master
public import Library.Strings.Kmp.Master
public import Library.Trees.Avl.Master
public import Library.Trees.AvlDelete.Master
public import Library.Trees.Search.Master
public import Library.Trees.WordTree.Master

@[expose] public section

/-! The registry of the library's master theorems: one `Verified.Master` statement for each
function of the library sections of the algorithm index.  `master_registry` checks that each name
is such a statement, and `tools/source-layout` checks that every `*_master` theorem of the library
is listed here and that the index names it. -/

master_registry [
  Library.Arrays.BinarySearch.lowerBound_master,
  Library.Arrays.Filter.removeAll_master,
  Library.Arrays.Filter.below_master,
  Library.Arrays.Filter.clearUntil_master,
  Library.Arrays.MaxSegmentSum.mss_master,
  Library.Arrays.Range.evens_master,
  Library.Arrays.Repeat.repeated_master,
  Library.Arrays.Search.count_master,
  Library.Arrays.Search.firstAbove_master,
  Library.Arrays.Search.firstZero_master,
  Library.Arrays.Word.scaled_master,
  Library.Combinatorics.DancingLinks.count_master,
  Library.Combinatorics.DancingLinks.valid_master,
  Library.Combinatorics.NextPermutation.nextPerm_master,
  Library.Graphs.Dijkstra.dijkstra_master,
  Library.Graphs.TopologicalSort.topoSort_master,
  Library.Graphs.UnionFind.classes_master,
  Library.Graphs.WeightedUnionFind.classes_master,
  Library.HashTables.LinearProbing.hashTable_master,
  Library.Hashing.Crc.Bitwise.crc32Reg_master,
  Library.Hashing.Crc.Bitwise.crc32Byte_master,
  Library.Hashing.Crc.Bitwise.crc32Word_master,
  Library.Hashing.Crc.crc32_master,
  Library.Hashing.Crc.crc32c_master,
  Library.Hashing.Crc.crc32Update_master,
  Library.Hashing.Crc.crc32cUpdate_master,
  Library.Hashing.Hmac.hmacSha256_master,
  Library.Hashing.Hmac.hmacSha512_master,
  Library.Hashing.Sha256.sha256_master,
  Library.Hashing.Sha256.sha224_master,
  Library.Hashing.Sha3.sha3_224_master,
  Library.Hashing.Sha3.sha3_256_master,
  Library.Hashing.Sha3.sha3_384_master,
  Library.Hashing.Sha3.sha3_512_master,
  Library.Hashing.Sha3.shake128_master,
  Library.Hashing.Sha3.shake256_master,
  Library.Hashing.Sha512.sha512_master,
  Library.Hashing.Sha512.sha384_master,
  Library.Hashing.Sha512.sha512_256_master,
  Library.Hashing.Sha512.sha512_224_master,
  Library.Hashing.SipHash.siphash24_master,
  Library.Hashing.SipHash.siphash13_master,
  Library.Hashing.XxHash64.xxh64_master,
  Library.Lists.Word.listSum_master,
  Library.Lists.Word.range_master,
  Library.Lists.Word.sum_master,
  Library.Lists.Word.reverse_master,
  Library.Lists.Word.increment_master,
  Library.Numerics.Arithmetic.BinaryGcd.binaryGcd_master,
  Library.Numerics.Arithmetic.CeilSqrt.ceilSqrt_master,
  Library.Numerics.Arithmetic.Fma.fma_master,
  Library.Numerics.Arithmetic.Gcd.gcd_master,
  Library.Numerics.Arithmetic.MillerRabin.powMod_master,
  Library.Numerics.Arithmetic.MillerRabin.test_master,
  Library.Numerics.Arithmetic.ModInverse.modInverse_master,
  Library.Numerics.Arithmetic.PrimeFactors.compute_master,
  Library.Numerics.Arithmetic.Sieve.primes_master,
  Library.Numerics.Arithmetic.Uscale.mulSmall_master,
  Library.Numerics.Arithmetic.Uscale.shl_master,
  Library.Numerics.Arithmetic.Uscale.le_master,
  Library.Numerics.Arithmetic.Uscale.sub_master,
  Library.Numerics.Arithmetic.Uscale.wordBits_master,
  Library.Numerics.Arithmetic.Uscale.bitLen_master,
  Library.Numerics.Arithmetic.Uscale.divBits_master,
  Library.Numerics.Arithmetic.Uscale.scaledQuot_master,
  Library.Numerics.Arithmetic.Uscale.mulPow10_master,
  Library.Numerics.Arithmetic.Uscale.pow10_master,
  Library.Numerics.Bounds.absBits_master,
  Library.Numerics.Bounds.finite_master,
  Library.Numerics.Bounds.nextUpBits_master,
  Library.Numerics.Bounds.nextDownBits_master,
  Library.Numerics.Bounds.endpoint_master,
  Library.Numerics.Bounds.outAdd_master,
  Library.Numerics.Bounds.outSub_master,
  Library.Numerics.Bounds.outMul_master,
  Library.Numerics.Bounds.outDiv_master,
  Library.Numerics.Bounds.outSqrt_master,
  Library.Numerics.Decimal.Int64Text.printInt64_master,
  Library.Numerics.Decimal.Int64Text.readInt64_master,
  Library.Numerics.Decimal.ParseFloat.parse64_master,
  Library.Numerics.Decimal.ParseFloat.parse32_master,
  Library.Numerics.Decimal.PrintFloat.print64_master,
  Library.Numerics.Decimal.PrintFloat.print64Ecma_master,
  Library.Numerics.Decimal.PrintFloat.print32_master,
  Library.Numerics.Decimal.PrintFloat.print32Ecma_master,
  Library.Numerics.ErrorFree.twoSum_master,
  Library.Numerics.ErrorFree.fastTwoSum_master,
  Library.Numerics.ErrorFree.split_master,
  Library.Numerics.ErrorFree.twoProduct_master,
  Library.Numerics.ErrorFree.twoProductFma_master,
  Library.Numerics.ErrorFree.kahanSum_master,
  Library.Numerics.ErrorFree.sum2_master,
  Library.Numerics.ErrorFree.dot2_master,
  Library.Numerics.Filters.Cic.cic_master,
  Library.Numerics.Float64.Asin.asin_master,
  Library.Numerics.Float64.Asin.acos_master,
  Library.Numerics.Float64.Asinh.asinh_master,
  Library.Numerics.Float64.Asinh.acosh_master,
  Library.Numerics.Float64.Asinh.atanh_master,
  Library.Numerics.Float64.Atan.atan_master,
  Library.Numerics.Float64.Atan.atan2_master,
  Library.Numerics.Float64.Bessel.j0_master,
  Library.Numerics.Float64.Bessel.j1_master,
  Library.Numerics.Float64.Bessel.y0_master,
  Library.Numerics.Float64.Bessel.y1_master,
  Library.Numerics.Float64.Bessel.jn_master,
  Library.Numerics.Float64.Bessel.yn_master,
  Library.Numerics.Float64.Cbrt.cbrt_master,
  Library.Numerics.Float64.Erf.erf_master,
  Library.Numerics.Float64.Erfc.erfc_master,
  Library.Numerics.Float64.Exp.exp_master,
  Library.Numerics.Float64.Exp2.exp2_master,
  Library.Numerics.Float64.Exp2.exp10_master,
  Library.Numerics.Float64.Hypot.hypot_master,
  Library.Numerics.Float64.Lgamma.lgamma_master,
  Library.Numerics.Float64.Lgamma.lgammaR_master,
  Library.Numerics.Float64.Log.log_master,
  Library.Numerics.Float64.Log10.log10_master,
  Library.Numerics.Float64.Log1p.log1p_master,
  Library.Numerics.Float64.Log2.log2_master,
  Library.Numerics.Float64.LogSumExp.logistic_master,
  Library.Numerics.Float64.LogSumExp.log1pexp_master,
  Library.Numerics.Float64.LogSumExp.logsumexp_master,
  Library.Numerics.Float64.Pow.pow_master,
  Library.Numerics.Float64.Remainder.fmod_master,
  Library.Numerics.Float64.Remainder.remquo_master,
  Library.Numerics.Float64.Remainder.remainder_master,
  Library.Numerics.Float64.Rounding.trunc_master,
  Library.Numerics.Float64.Rounding.floor_master,
  Library.Numerics.Float64.Rounding.ceil_master,
  Library.Numerics.Float64.Rounding.round_master,
  Library.Numerics.Float64.Rounding.rint_master,
  Library.Numerics.Float64.Rounding.frexp_master,
  Library.Numerics.Float64.Rounding.ilogb_master,
  Library.Numerics.Float64.Rounding.logb_master,
  Library.Numerics.Float64.Rounding.copysign_master,
  Library.Numerics.Float64.Rounding.ldexp_master,
  Library.Numerics.Float64.Rounding.scalbn_master,
  Library.Numerics.Float64.SinCos.sincos_master,
  Library.Numerics.Float64.Sinh.sinh_master,
  Library.Numerics.Float64.Sinh.cosh_master,
  Library.Numerics.Float64.Sinpi.sinpi_master,
  Library.Numerics.Float64.Sinpi.cospi_master,
  Library.Numerics.Float64.Sinpi.tanpi_master,
  Library.Numerics.Float64.Tan.tan_master,
  Library.Numerics.Float64.Tanh.expm1_master,
  Library.Numerics.Float64.Tanh.tanh_master,
  Library.Numerics.Float64.Tgamma.tgamma_master,
  Library.Numerics.Float64.Trig.sin_master,
  Library.Numerics.Float64.Trig.cos_master,
  Library.Numerics.Fourier.twiddle_master,
  Library.Numerics.Fourier.dft_master,
  Library.Numerics.Fourier.inverse_master,
  Library.Numerics.Fourier.powerSpectrum_master,
  Library.Numerics.Interval.fmin_master,
  Library.Numerics.Interval.fmax_master,
  Library.Numerics.Interval.make_master,
  Library.Numerics.Interval.point_master,
  Library.Numerics.Interval.join_master,
  Library.Numerics.Interval.add_master,
  Library.Numerics.Interval.sub_master,
  Library.Numerics.Interval.neg_master,
  Library.Numerics.Interval.extreme_master,
  Library.Numerics.Interval.mulEnd_master,
  Library.Numerics.Interval.mul_master,
  Library.Numerics.Interval.divEnd_master,
  Library.Numerics.Interval.divCore_master,
  Library.Numerics.Interval.div_master,
  Library.Numerics.Interval.sqrt_master,
  Library.Numerics.Interval.abs_master,
  Library.Numerics.Interval.clamp_master,
  Library.Numerics.Interval.outward2_master,
  Library.Numerics.Interval.increasing_master,
  Library.Numerics.Interval.decreasing_master,
  Library.Numerics.Interval.Elementary.hull_master,
  Library.Numerics.Interval.Elementary.intersection_master,
  Library.Numerics.Interval.Elementary.meet_master,
  Library.Numerics.Interval.Elementary.expI_master,
  Library.Numerics.Interval.Elementary.expm1I_master,
  Library.Numerics.Interval.Elementary.exp2I_master,
  Library.Numerics.Interval.Elementary.exp10I_master,
  Library.Numerics.Interval.Elementary.log1pI_master,
  Library.Numerics.Interval.Elementary.log2I_master,
  Library.Numerics.Interval.Elementary.log10I_master,
  Library.Numerics.Interval.Elementary.atanI_master,
  Library.Numerics.Interval.Elementary.asinI_master,
  Library.Numerics.Interval.Elementary.acosI_master,
  Library.Numerics.Interval.Elementary.sinhI_master,
  Library.Numerics.Interval.Elementary.coshI_master,
  Library.Numerics.Interval.Elementary.tanhI_master,
  Library.Numerics.Interval.Elementary.erfI_master,
  Library.Numerics.Interval.Elementary.erfcI_master,
  Library.Numerics.Interval.Elementary.tanI_master,
  Library.Numerics.Interval.Elementary.pownI_master,
  Library.Numerics.Interval.Elementary.powI_master,
  Library.Numerics.Interval.Elementary.atan2I_master,
  Library.Numerics.Interval.Elementary.hypotI_master,
  Library.Numerics.Interval.Elementary.hypotCore_master,
  Library.Numerics.Interval.Elementary.outward3_master,
  Library.Numerics.Interval.Elementary.increasing4_master,
  Library.Numerics.Limiters.Minmod.minmod_master,
  Library.Numerics.LinearAlgebra.Binary32.scale32_master,
  Library.Numerics.LinearAlgebra.Binary32.axpyArray32_master,
  Library.Numerics.LinearAlgebra.Binary32.add32_master,
  Library.Numerics.LinearAlgebra.Binary32.matVec32_master,
  Library.Numerics.LinearAlgebra.Binary32.linear32_master,
  Library.Numerics.LinearAlgebra.Float64.dot_master,
  Library.Numerics.LinearAlgebra.Float64.axpy_master,
  Library.Numerics.LinearAlgebra.Float64.grid_master,
  Library.Numerics.LinearAlgebra.Float64.matVec_master,
  Library.Numerics.LinearAlgebra.Float64.matMul_master,
  Library.Numerics.LinearAlgebra.Float64.matMulT_master,
  Library.Numerics.LinearAlgebra.Float64.add_master,
  Library.Numerics.MultiPrecision.add_master,
  Library.Numerics.MultiPrecision.sub_master,
  Library.Numerics.MultiPrecision.mul_master,
  Library.Numerics.MultiPrecision.divide_master,
  Library.Numerics.Polynomial.horner_master,
  Library.Numerics.Polynomial.hornerDeriv_master,
  Library.Numerics.Polynomial.hornerI_master,
  Library.Numerics.Polynomial.hornerDerivI_master,
  Library.Numerics.Polynomial.centered_master,
  Library.Numerics.Polynomial.clenshaw_master,
  Library.Numerics.Polynomial.compHorner_master,
  Library.Numerics.Reductions.Float64.total_master,
  Library.Numerics.Reductions.Float64.select_master,
  Library.Numerics.Reductions.Float64.largest_master,
  Library.Numerics.Reductions.Float64.sumRange_master,
  Library.Numerics.Reductions.Word.sumArray_master,
  Library.Numerics.Reductions.Word.productArray_master,
  Library.Numerics.Reductions.Word.xorArray_master,
  Library.Numerics.Statistics.Mean.mean_master,
  Library.Numerics.Statistics.SumSquares.sumSquares_master,
  Library.Queues.BinaryHeap.heapQueue_master,
  Library.Random.Lcg.step_master,
  Library.Random.Lcg.advance_master,
  Library.Random.Lcg.jump_master,
  Library.Random.ParkMiller.step_master,
  Library.Random.ParkMiller.advance_master,
  Library.Random.ParkMiller.seed_master,
  Library.Random.Sampling.shuffle_master,
  Library.Random.Sampling.sample_master,
  Library.Random.Sampling.reservoir_master,
  Library.Random.SplitMix64.splitMix_master,
  Library.Random.SplitMix64.unitFloat_master,
  Library.Random.Xorshift.step_master,
  Library.Random.Xorshift.advance_master,
  Library.Random.Xorshift.jump_master,
  Library.Regex.matchWith_master,
  Library.Sorting.Find.select_master,
  Library.Sorting.FloatKeys.key_master,
  Library.Sorting.FloatKeys.unkey_master,
  Library.Sorting.FloatKeys.keyOfFloat_master,
  Library.Sorting.FloatKeys.sortF64_master,
  Library.Sorting.FloatKeys.selectF64_master,
  Library.Sorting.FloatKeys.lowerBoundF64_master,
  Library.Sorting.FloatKeys.argsortF64_master,
  Library.Sorting.FloatKeys.gather_master,
  Library.Sorting.FloatKeys.mergeRuns_master,
  Library.Sorting.FloatKeys.mergeF64_master,
  Library.Sorting.Heapsort.heapsort_master,
  Library.Sorting.Insertion.sortInsert_master,
  Library.Sorting.MergeSort.mergeSort_master,
  Library.Sorting.Quicksort.quicksort_master,
  Library.Sorting.RadixSort.radixSort_master,
  Library.Sorting.Shellsort.shellsort_master,
  Library.Sorting.StraightInsertion.straightInsertion_master,
  Library.Strings.Kmp.occurrences_master,
  Library.Trees.Avl.search_master,
  Library.Trees.Avl.insert_master,
  Library.Trees.AvlDelete.delete_master,
  Library.Trees.Search.search_master,
  Library.Trees.Search.insert_master,
  Library.Trees.WordTree.size_master,
  Library.Trees.WordTree.sum_master,
  Library.Trees.WordTree.height_master,
  Library.Trees.WordTree.incr_master,
  Library.Trees.WordTree.setKey_master,
  Library.Trees.WordTree.insert_master,
  Library.Trees.WordTree.leftChild_master,
  Library.Trees.WordTree.splitRoot_master]
