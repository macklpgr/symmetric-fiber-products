import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The potential used when counting pairs of intersecting relative face images.
The two events at the same height may be points or open intervals.
-/

noncomputable section
namespace Kalai.Fiber

def saving (u v m n : ℝ) := u * v - max (u-m) 0 * max (v-n) 0

private theorem saving_eq {u v m n : ℝ} :
    saving u v m n = min u m * v + max (u-m) 0 * min v n := by
  unfold saving
  rcases le_total u m with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rcases le_total v n with j|j
  · rw [min_eq_left j, max_eq_right (sub_nonpos.mpr j)]
    ring
  rw [min_eq_right j, max_eq_left (sub_nonneg.mpr j)]
  ring

theorem saving_mono {u v U V m n : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (h : u ≤ U) (j : v ≤ V) :
    saving u v m n ≤ saving U V m n := by
  rw [saving_eq, saving_eq]
  exact add_le_add (mul_le_mul (min_le_min_right m h) j hv (le_min (hu.trans h) hm))
    (mul_le_mul (max_le_max (sub_le_sub h (le_refl m)) (le_refl 0)) (min_le_min_right n j)
      (le_min hv hn) (le_max_right _ _))

theorem saving_pos {u v x y p q s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : u ≤ x+p) (j : v ≤ y+q) :
    saving u v (p+s) (q+t) ≤ x*(q+t) + y*(p+s) + p*q + s*t := by
  refine (saving_mono hu hv (add_nonneg hp hs) (add_nonneg hq ht) h j).trans ?_
  unfold saving
  rw [show x+p-(p+s) = x-s by ring, show y+q-(q+t) = y-t by ring]
  have nn := mul_nonneg (le_max_right (x-s) 0) (le_max_right (y-t) 0)
  rcases le_total x s with hxs|hxs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxs) hy, mul_nonneg hx ht, mul_nonneg hs ht]
  rcases le_total y t with hyt|hyt
  · nlinarith [mul_nonneg (sub_nonneg.mpr hyt) hx, mul_nonneg hy hs, mul_nonneg hs ht]
  rw [max_eq_left (sub_nonneg.mpr hxs), max_eq_left (sub_nonneg.mpr hyt)]
  nlinarith [mul_nonneg hs ht]

theorem saving_zero {u v x y s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : u ≤ x+s) (j : v ≤ y+t) :
    saving u v s t ≤ x*t + y*s + s*t := by
  refine (saving_mono hu hv hs ht h j).trans ?_
  unfold saving
  rw [add_sub_cancel_right, add_sub_cancel_right, max_eq_left hx, max_eq_left hy]
  exact le_of_eq (by ring)

def cost (a c : ℝ) := max ((a - c)/2) 0

theorem cost_step (a b : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    cost a (b+2*m) = max (cost a b-m) 0 := by
  unfold cost
  rw [show (a - (b + 2*m))/2 = (a-b)/2 - m by ring]
  rcases le_total ((a-b)/2) 0 with h|h
  · rw [max_eq_right h, max_eq_right (show (a-b)/2 - m ≤ 0 by linarith),
      max_eq_right (show 0 - m ≤ 0 by linarith)]
  rw [max_eq_left h]

theorem finish {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a ≤ 3*c) (hd : b ≤ 3*d) :
    a*b ≤ 3*(c*d+2*cost a c*cost b d) := by
  have gain : 0 ≤ cost a c * cost b d :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  rcases le_total a c with h|h
  · nlinarith [mul_le_mul h hd hb (ha.trans h)]
  rcases le_total b d with g|g
  · nlinarith [mul_le_mul g hc ha (hb.trans g)]
  unfold cost
  rw [max_eq_left (show 0 ≤ (a-c)/2 by linarith),
      max_eq_left (show 0 ≤ (b-d)/2 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)]

open Finset
open scoped Classical

theorem telescope (S : Finset ℝ) (V : Finset ℝ → ℝ) :
    ∑ x ∈ S, (V (S.filter fun y => y < x) - V (S.filter fun y => y ≤ x))
        = V ∅ - V S := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have hn : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have l : (insert a s).filter (fun y => y < a) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem h
    have r : (insert a s).filter (fun y => y ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact le_rfl
      · exact (h _ hi).le
    rw [sum_insert hn, l, r]
    have eq (x : ℝ) (hx : x ∈ s) :
        V ((insert a s).filter fun y => y < x) -
        V ((insert a s).filter fun y => y ≤ x) =
        V (s.filter fun y => y < x) - V (s.filter fun y => y ≤ x) := by
      rw [filter_insert, ite_eq_right (not_lt.mpr (h x hx).le), filter_insert,
        ite_eq_right (not_le.mpr (h x hx))]
    rw [sum_congr (s₁ := s) (s₂ := s) rfl eq, ih]
    ring

end Kalai.Fiber
