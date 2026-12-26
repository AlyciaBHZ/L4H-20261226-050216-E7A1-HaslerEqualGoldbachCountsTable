import Tables
open Hasler
lemma block401 (k : ℕ) (a : 401 ≤ k) (b : k < 481) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 401 80 (by decide) (by decide +kernel) k a b
lemma block481 (k : ℕ) (a : 481 ≤ k) (b : k < 561) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 481 80 (by decide) (by decide +kernel) k a b
lemma block561 (k : ℕ) (a : 561 ≤ k) (b : k < 641) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 561 80 (by decide) (by decide +kernel) k a b
lemma block641 (k : ℕ) (a : 641 ≤ k) (b : k < 721) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 641 80 (by decide) (by decide +kernel) k a b
lemma block721 (k : ℕ) (a : 721 ≤ k) (b : k < 801) :
    oddPairCount k = oddPairCount (k+1) ↔ k ∈ haslerIndices :=
  result 721 80 (by decide) (by decide +kernel) k a b
