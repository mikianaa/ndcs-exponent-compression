/-
Copyright (c) 2026 Yu Hashimoto. Released under the MIT license (see LICENSE at the repository root).
Prime-valued designated elements for every routed singleton-free list.
-/
import NDCS.ListInstRule
import Mathlib.Data.Nat.Nth

namespace NDCS
namespace ListInst

open Finset Assembly

noncomputable def primeRepair (B x : ℕ) : ℕ :=
  if x.Prime ∧ 5≤x then x else Nat.nth Nat.Prime (B+5+x)

theorem primeRepair_valid (B x : ℕ) : (primeRepair B x).Prime ∧ 5≤primeRepair B x := by
  classical
  unfold primeRepair
  split_ifs with h
  · exact h
  · refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _,?_⟩
    have hle : B+5+x ≤ Nat.nth Nat.Prime (B+5+x) :=
      Nat.le_nth (fun hf=> (Nat.infinite_setOf_prime hf).elim)
    omega

theorem primeRepair_id (B : ℕ) {x : ℕ} (hx : x.Prime ∧ 5≤x) :
    primeRepair B x=x := by simp [primeRepair,hx]

theorem primeRepair_inj (B : ℕ) : Set.InjOn (primeRepair B) (Set.Iic B) := by
  intro x hx y hy he
  have hxB : x≤B := hx
  have hyB : y≤B := hy
  classical
  unfold primeRepair at he
  split_ifs at he with h1 h2 h2
  · exact he
  · have hle : B+5+y ≤ Nat.nth Nat.Prime (B+5+y) :=
      Nat.le_nth (fun hf=> (Nat.infinite_setOf_prime hf).elim)
    omega
  · have hle : B+5+x ≤ Nat.nth Nat.Prime (B+5+x) :=
      Nat.le_nth (fun hf=> (Nat.infinite_setOf_prime hf).elim)
    omega
  · have h := Nat.nth_injective Nat.infinite_setOf_prime he
    omega

theorem elems_ruleMap (f : ℕ→ℕ) (r : Rule ℕ) : elems (ruleMap f r) = (elems r).image f := by
  cases r <;> simp [elems,ruleMap]

theorem repairRule (r : Rule ℕ) (hr : r.Distinct) (hs : Assembly.StarOK r) :
    ∃ r' : Rule ℕ, r'.Distinct ∧ Assembly.StarOK r' ∧ Assembly.keyOf r'=Assembly.keyOf r ∧
      (∀ e∈elems r', e.Prime ∧ 5≤e) ∧
      ∀ S : Finset ℕ, (∀ e∈S,e.Prime ∧ 5≤e) → r.Permits S → r'.Permits S := by
  classical
  let B := (elems r).sup id
  let f := primeRepair B
  refine ⟨ruleMap f r,distinct_ruleMap f r ?_ hr,?_,?_,?_,?_⟩
  · intro x hx y hy he
    exact primeRepair_inj B (show x≤B from le_sup (f:=id) hx) (show y≤B from le_sup (f:=id) hy) he
  · cases r <;> try trivial
    rename_i c x y z
    simp only [Assembly.StarOK] at hs ⊢
    change f c=5∨f c=7∨(11≤f c∧(f c).Prime)
    have hc : c.Prime∧5≤c := by rcases hs with rfl|rfl|h <;> first | decide | exact ⟨h.2,by omega⟩
    rwa [show f c=c from primeRepair_id B hc]
  · cases r <;> try rfl
    rename_i c x y z
    have hc : c.Prime∧5≤c := by
      simp only [Assembly.StarOK] at hs
      rcases hs with rfl|rfl|h <;> first | decide | exact ⟨h.2,by omega⟩
    simp only [ruleMap,Assembly.keyOf]
    rw [show f c=c from primeRepair_id B hc]
  · intro x hx
    rw [elems_ruleMap] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact primeRepair_valid B y
  · intro S hS h
    have hfix : ∀ x∈S, f x=x := fun x hx=>primeRepair_id B (hS x hx)
    have hI : Set.InjOn f S := by intro x hx y hy he; rwa [hfix x hx,hfix y hy] at he
    have himage : S.image f=S := by
      ext x
      constructor
      · intro hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; rwa [hfix y hy]
      · intro hx; exact mem_image.mpr ⟨x,hx,hfix x hx⟩
    have hp := permits_ruleMap f r S hI h
    rwa [himage] at hp

end ListInst
end NDCS


