import Tables
open Hasler
lemma block801 (k : ℕ) (a : 801 ≤ k) (b : k < 881) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 801 80 (by decide) (by decide +kernel) k a b
lemma block881 (k : ℕ) (a : 881 ≤ k) (b : k < 961) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 881 80 (by decide) (by decide +kernel) k a b
lemma block961 (k : ℕ) (a : 961 ≤ k) (b : k < 1041) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 961 80 (by decide) (by decide +kernel) k a b
lemma block1041 (k : ℕ) (a : 1041 ≤ k) (b : k < 1121) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1041 80 (by decide) (by decide +kernel) k a b
lemma block1121 (k : ℕ) (a : 1121 ≤ k) (b : k < 1201) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 1121 80 (by decide) (by decide +kernel) k a b
