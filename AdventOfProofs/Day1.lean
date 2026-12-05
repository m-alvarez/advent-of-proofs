module

import Mathlib.Tactic.Set
import Mathlib.Tactic.ApplyAt
import Mathlib.Data.Nat.Notation
import Std.Data.TreeMap
import Init.Data.List.Pairwise

namespace Day1

open Std

abbrev ID := ℕ

def frequencies (items : List ID) : TreeMap ID ℕ :=
  match items with
  | [] => ∅
  | item :: items =>
    let freqs := frequencies items
    freqs.insert item (freqs.getD item 0 + 1)

lemma frequencies_counts (items : List ID) (x : ID) :
  (frequencies items).getD x 0 = items.count x := by
  induction items with
  | nil =>
    simp [frequencies]
  | cons hd tl ih =>
    by_cases h_eq : hd = x
    . rw [h_eq]
      simp [frequencies]
      trivial
    . rw [List.count_cons]
      have h_neq : (hd == x) = false := by simp [h_eq]
      rw [h_neq] ; simp [frequencies]
      rw [TreeMap.getD_insert]
      simp [h_eq]
      exact ih

lemma frequencies_mem (items : List ID) (x : ID) :
  x ∈ frequencies items ↔ x ∈ items := by
  induction items with
  | nil => simp [frequencies]
  | cons item items ih =>
    simp [frequencies] at *
    grind

def most_common (most : List ID) (elts : List ID) :=
  ∀ x ∈ most,
  ∀ y ∈ elts,
  List.count x elts < List.count y elts → y ∈ most

@[reducible]
def freq_order : ID × ℕ → ID × ℕ → Bool
  | (_a, freq_a), (_b, freq_b) => freq_b ≤ freq_a

lemma freq_order_trans (a b c : ID × ℕ) : freq_order a b → freq_order b c → freq_order a c := by
  simp [freq_order] ; grind

lemma freq_order_total (a b : ID × ℕ) : freq_order a b || freq_order b a := by
  simp [freq_order] ; grind

@[reducible]
def frequencies_sorted (elts : List ID) :=
  (frequencies elts).toList.mergeSort freq_order

lemma frequencies_sorted_pairwise (elts : List ID)
: (frequencies_sorted elts).Pairwise (fun x y => freq_order x y = true) :=
  (frequencies elts).toList.pairwise_mergeSort freq_order_trans freq_order_total

lemma frequencies_sorted_mem (elts : List ID) (id : ID) (c : ℕ)
: (id, c) ∈ frequencies_sorted elts ↔ id ∈ elts ∧ c = elts.count id := by
  constructor
  . intro id_c_in_freqs
    simp at id_c_in_freqs
    have q : (frequencies elts)[id]?.getD 0 = c := by
      rw [id_c_in_freqs] ; simp
    rw [←TreeMap.getD_eq_getD_getElem?] at q
    rw [frequencies_counts] at q ; constructor
    . apply (frequencies_mem _ _).mp
      grind
    . symm ; trivial
  . rintro ⟨ id_in_elts, c_eq_count ⟩
    unfold frequencies_sorted
    apply List.mem_mergeSort.mpr
    rw [TreeMap.mem_toList_iff_getElem?_eq_some]
    have h_mem := (frequencies_mem elts id).mpr id_in_elts
    have h_count := frequencies_counts elts id
    apply TreeMap.mem_iff_isSome_getElem?.mp at h_mem
    rw [TreeMap.getD_eq_getD_getElem?, ← c_eq_count] at h_count
    cases h_opt : (frequencies elts)[id]?
    . rw [h_opt] at h_mem ; simp at h_mem
    . rw [h_opt] at h_count ; simp at h_count ; rw [h_count]

def pick_most_common (k : Nat) (elts : List ID) : List ID :=
  let most_common := (frequencies_sorted elts).take k
  let elts := most_common.map (fun (a, _freq_a) => a)
  elts

theorem pick_most_common_is_most_common
  (k : Nat)
  (elts : List ID)
: most_common (pick_most_common k elts) elts := by
  simp [most_common]
  intro x x_in_elts y y_in_elts y_more_common

  simp [pick_most_common] at x_in_elts ⊢
  set freqs := ((frequencies elts).toList.mergeSort freq_order)

  have xc_in_freqs : (x, elts.count x) ∈ (List.take k freqs) := by
    rw [← List.map_take] at x_in_elts
    apply (List.mem_map.mp) at x_in_elts
    rcases x_in_elts with ⟨ ⟨x1, c1⟩ ,  ⟨ h1, h_eq ⟩ ⟩ ; simp at h_eq ; rw [h_eq] at h1

    have c1_is_count : c1 = elts.count x := by
      apply List.mem_of_mem_take at h1
      have ⟨_, h2⟩ := (frequencies_sorted_mem elts x c1).mp h1
      trivial
    rw [←c1_is_count] ; exact h1

  rw [← List.map_take] at *
  apply List.mem_map.mpr
  exists (y, elts.count y)
  symm ; constructor <;> try trivial

  have either : (y, elts.count y) ∈ List.take k freqs ∨ (y, elts.count y) ∈ List.drop k freqs := by
    have yc_in_freqs : (y, elts.count y) ∈ freqs := by
      rw [frequencies_sorted_mem]
      constructor <;> trivial
    apply List.mem_append.mp
    rw [List.take_append_drop] ; exact yc_in_freqs

  cases either with
  | inl _ => trivial
  | inr y_in_drop =>
    have freqs_pq := frequencies_sorted_pairwise elts
    have h := freqs_pq.rel_of_mem_take_of_mem_drop xc_in_freqs y_in_drop
    simp at h
    apply Nat.le_lt_asymm at h
    apply h at y_more_common
    exact False.elim y_more_common


def solve (elts : List ID) :=
  List.prod (pick_most_common 3 elts)

def input_file : System.FilePath := "Day1.data"

public def solution : IO Nat := do
  let lines ← IO.FS.lines input_file
  let lines := lines.toList
  let items ← lines.mapM fun line =>
    match line.trimAscii.toString.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"Invalid number: {line}")
  return (solve items)
