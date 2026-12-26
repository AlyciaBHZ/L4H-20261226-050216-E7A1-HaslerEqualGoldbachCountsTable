import Target
import Mathlib
namespace Hasler
open Finset

def scan (mask k : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if k < p then 0 else
      (if mask.testBit (2*k-p) then 1 else 0) + scan mask k ps

lemma sound (mask k : ℕ) (l : List ℕ) (h : l.Pairwise (· < ·)) (lo : ∀ i ∈ l, 3 ≤ i)
    (m : ∀ i ≤ 3946, mask.testBit i = true ↔ 3 ≤ i ∧ Nat.Prime i)
    (u : k ≤ 1973) :
    scan mask k l = (l.toFinset.filter fun p => p ≤ k ∧ Nat.Prime (2*k-p)).card := by
  induction l with
  | nil => simp [scan]
  | cons p ps ih =>
    have v := List.pairwise_cons.mp h
    have np : p ∉ ps := fun t => (lt_irrefl p) (v.1 p t)
    rw [scan,List.toFinset_cons,filter_insert]
    by_cases a : k < p
    · rw [ite_eq_left a,ite_eq_right (by omega)]
      symm
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨b,c,_⟩ := mem_filter.mp hx
        have := v.1 x (List.mem_toFinset.mp b)
        omega
    · rw [ite_eq_right a,ih v.2 (fun i hi => lo i (by simp [hi]))]
      have e : p ≤ k := by omega
      have z : 3 ≤ p → (mask.testBit (2*k-p) = true ↔ Nat.Prime (2*k-p)) := by
        intro d
        rw [m _ (by omega),and_iff_right (by omega)]
      have no : p ∉ ps.toFinset.filter (fun x => x ≤ k ∧ Nat.Prime (2*k-x)) := by simp [np]
      by_cases hp : Nat.Prime (2*k-p)
      · rw [ite_eq_left ((z (lo p (by simp))).mpr hp),ite_eq_left ⟨e,hp⟩,card_insert_of_notMem no,add_comm]
      · rw [ite_eq_right (mt (z (lo p (by simp))).mp hp),ite_eq_right (fun a => hp a.2),zero_add]

lemma correct (mask k : ℕ) (l : List ℕ) (h : l.Pairwise (· < ·))
    (m : ∀ i ≤ 3946, mask.testBit i = true ↔ 3 ≤ i ∧ Nat.Prime i)
    (w : ∀ i ≤ 1973, i ∈ l ↔ mask.testBit i = true)
    (lo : ∀ i ∈ l, 3 ≤ i) (u : k ≤ 1973) :
    scan mask k l = oddPairCount k := by
  rw [sound mask k l h lo m u]
  unfold oddPairCount
  congr 1
  ext i
  simp only [mem_filter,List.mem_toFinset,mem_range,Nat.lt_succ_iff]
  by_cases e : i ≤ k
  · rw [w i (by omega),m i (by omega)]
    tauto
  · tauto
end Hasler
