import Kalai.FiberStep

/-! Images of relative interiors on a line, allowing isolated points. -/

noncomputable section
namespace Kalai.Fiber
open Finset
open scoped Classical

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_of_true {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
@[simp] theorem ind_of_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind,h]
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp

structure Window where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

namespace Window
variable (A B : Window)
def point (t : ℝ) : Prop := A.lo = t ∧ A.hi = t
def through (t : ℝ) : Prop := A.lo < t ∧ t < A.hi
def start (t : ℝ) : Prop := A.lo = t ∧ t < A.hi
def has (t : ℝ) : Prop := A.point t ∨ A.through t
def hits (t : ℝ) : Prop := ∃ z, -t < z ∧ z < t ∧ A.has z
def meets : Prop := ∃ z, A.has z ∧ B.has z
def flip : Window := ⟨-A.hi,-A.lo,neg_le_neg A.valid⟩

theorem flip_has (t : ℝ) : A.flip.has t ↔ A.has (-t) := by
  simp only [has, flip, point, through, neg_eq_iff_eq_neg, neg_lt, lt_neg]
  tauto

theorem has_mem {t : ℝ} (h : A.has t) : A.lo ≤ t ∧ t ≤ A.hi := by
  rcases h with h|h
  · exact ⟨h.1.le,h.2.ge⟩
  · exact ⟨h.1.le,h.2.le⟩

def X (t : ℝ) := ind (A.through t)
def P (t : ℝ) := ind (0 < t ∧ A.point t)
def S (t : ℝ) := ind (0 ≤ t ∧ A.start t)
def M (t : ℝ) := A.P t + A.S t
def C := ind (A.has 0)
def K (t : ℝ) := A.X t * B.M t + B.X t * A.M t + A.P t * B.P t + A.S t * B.S t

theorem M_nonneg (t : ℝ) : 0 ≤ A.M t := add_nonneg (ind_nn _) (ind_nn _)
theorem K_nonneg (t : ℝ) : 0 ≤ A.K B t :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (ind_nn _) (B.M_nonneg _))
    (mul_nonneg (ind_nn _) (A.M_nonneg _))) (mul_nonneg (ind_nn _) (ind_nn _)))
    (mul_nonneg (ind_nn _) (ind_nn _))

theorem M_eq (t : ℝ) :
    A.M t = ind (A.lo = t ∧ (0 < t ∨ (t = 0 ∧ t < A.hi))) := by
  by_cases h : A.lo = t
  · rcases eq_or_lt_of_le (show t ≤ A.hi by rw [← h]; exact A.valid) with hc|hc
    · simp [M,P,S,point,start,h,hc]
    simp only [M,P,S,point,start,h,ne_of_gt hc,hc, and_false, and_true,
      true_and,not_false_eq_true,ind_of_false,zero_add]
    simp [show (0 < t ∨ t = 0) ↔ 0 ≤ t by exact (le_iff_lt_or_eq.trans
      (or_congr Iff.rfl eq_comm)).symm]
  simp [M,P,S,point,start,h]

theorem hits_eq {t : ℝ} (ht : 0 < t) :
    A.hits t ↔ A.lo < t ∧ -t < A.hi := by
  constructor
  · rintro ⟨z,hz,hz',hc⟩
    exact ⟨lt_of_le_of_lt (A.has_mem hc).1 hz',lt_of_lt_of_le hz (A.has_mem hc).2⟩
  · rintro ⟨hl,hr⟩
    rcases eq_or_lt_of_le A.valid with h|h
    · exact ⟨A.lo,h.symm ▸ hr,hl,Or.inl ⟨rfl,h.symm⟩⟩
    obtain ⟨y,l,r⟩ := exists_between (show max A.lo (-t) < min A.hi t from
      max_lt (lt_min h hl) (lt_min hr (by linarith)))
    exact ⟨y,(max_lt_iff.mp l).2,(lt_min_iff.mp r).2,Or.inr
      ⟨(max_lt_iff.mp l).1,(lt_min_iff.mp r).1⟩⟩

theorem has_price {t : ℝ} (ht : 0 < t) : ind (A.has t) = A.X t + A.P t := by
  by_cases h : A.point t
  · have ne : ¬ A.through t := fun he => he.1.ne h.1
    simp [has,X,P,h,ne,ht,ind]
  simp [has,X,P,h,ht,ind]

def positive := 0 < A.lo ∨ (A.lo = 0 ∧ A.lo < A.hi)

theorem trichotomy : (A.has 0 ∧ ¬ A.positive ∧ ¬ A.flip.positive) ∨
    (¬ A.has 0 ∧ A.positive ∧ ¬ A.flip.positive) ∨
    (¬ A.has 0 ∧ ¬ A.positive ∧ A.flip.positive) := by
  have v := A.valid
  simp only [positive,flip,has,point,through]
  rcases lt_trichotomy A.lo 0 with h|h|h <;>
    rcases lt_trichotomy A.hi 0 with g|g|g
  all_goals first | linarith | simp [*]
  all_goals grind

theorem sum_M (T : Finset ℝ) : ∑ t ∈ T, A.M t = ind (A.lo ∈ T ∧ A.positive) := by
  have h (t : ℝ) : A.M t = if t = A.lo then ind A.positive else 0 := by
    rw [A.M_eq]
    by_cases e : t = A.lo
    · subst t; simp [positive]
    simp [e,Ne.symm e]
  simp_rw [h]
  by_cases e : A.lo ∈ T <;> simp [e,ind]

theorem trichotomy_ind : A.C + ind A.positive + ind A.flip.positive = 1 := by
  rcases A.trichotomy with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    simp [C,a,b,c,ind]

theorem strip {t : ℝ} (h : 0 < t) :
    A.C + ind (A.lo < t ∧ A.positive) + ind (A.flip.lo < t ∧ A.flip.positive)
      = ind (A.hits t) := by
  rw [A.hits_eq h]
  rcases A.trichotomy with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have v := A.has_mem a
    have l : A.lo < t := v.1.trans_lt h
    have r : -t < A.hi := (neg_neg_of_pos h).trans_le v.2
    simp [C,a,b,c,l,r,ind]
  · have v : 0 ≤ A.lo := by rcases b with i|i; exact i.le; exact i.1.ge
    have r : -t < A.hi := (neg_neg_of_pos h).trans_le (v.trans A.valid)
    simp [C,a,b,c,r,ind]
  · have v : 0 ≤ A.flip.lo := by rcases c with i|i; exact i.le; exact i.1.ge
    have l : A.lo < t := A.valid.trans_lt ((neg_nonneg.mp v).trans_lt h)
    have r : A.flip.lo < t ↔ -t < A.hi := by change -A.hi < t ↔ _; constructor <;> intro h' <;> linarith
    simp [C,a,b,c,l,r,ind]

theorem M_iff {t : ℝ} : A.M t ≠ 0 ↔ A.lo = t ∧ A.positive := by
  rw [A.M_eq]
  by_cases e : A.lo = t <;> simp [ind, positive, e]
  grind

theorem XM_le (t : ℝ) : A.X t + A.M t ≤ 1 := by
  rw [A.M_eq]
  by_cases h : A.through t
  · simp [X,ind,h,h.1.ne]
  simp only [X,ind_of_false h,zero_add]
  unfold ind; split <;> simp

theorem K_le (t : ℝ) : A.K B t ≤ 1 := by
  have m := mul_le_mul (A.XM_le t) (B.XM_le t)
    (add_nonneg (show 0 ≤ B.X t from ind_nn _) (B.M_nonneg t)) zero_le_one
  have h1 : 0 ≤ A.X t * B.X t := mul_nonneg (ind_nn _) (ind_nn _)
  have h2 : 0 ≤ A.P t * B.S t := mul_nonneg (ind_nn _) (ind_nn _)
  have h3 : 0 ≤ A.S t * B.P t := mul_nonneg (ind_nn _) (ind_nn _)
  unfold K
  unfold M at m ⊢
  linarith

theorem positive_has {t : ℝ} (h : A.positive) (k : A.has t) : 0 < t := by
  rcases h with h|⟨h,l⟩
  · exact h.trans_le (A.has_mem k).1
  rcases k with k|k
  · exact False.elim (l.ne (k.1.trans k.2.symm))
  exact h ▸ k.1

theorem XM_witness {t : ℝ} (h : A.through t) (m : B.M t ≠ 0) :
    max A.lo B.lo = t ∧ A.meets B ∧ (A.positive ∨ B.positive) := by
  obtain ⟨e,p⟩ := (B.M_iff).mp m
  refine ⟨by rw [e,max_eq_right h.1.le],?_,Or.inr p⟩
  rcases B.valid.eq_or_lt with r|r
  · exact ⟨t,Or.inr h,Or.inl ⟨e,r.symm.trans e⟩⟩
  obtain ⟨z,l,g⟩ := exists_between (lt_min h.2 (show t < B.hi by rwa [← e]))
  exact ⟨z,Or.inr ⟨h.1.trans l,(lt_min_iff.mp g).1⟩,Or.inr
    ⟨e.trans_lt l,(lt_min_iff.mp g).2⟩⟩


theorem K_witness {t : ℝ} (hk : A.K B t ≠ 0) :
    max A.lo B.lo = t ∧ A.meets B ∧ (A.positive ∨ B.positive) := by
  have ne {p : Prop} (h : ind p ≠ 0) : p := of_not_not fun k => h (ind_of_false k)
  by_cases h : A.X t * B.M t = 0
  case neg => exact A.XM_witness B (ne (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h)
  by_cases h' : B.X t * A.M t = 0
  case neg =>
    obtain ⟨e,⟨y,r,l⟩,u⟩ := B.XM_witness A (ne (left_ne_zero_of_mul h'))
      (right_ne_zero_of_mul h')
    exact ⟨(max_comm _ _).trans e,⟨y,l,r⟩,u.symm⟩
  by_cases q : A.P t * B.P t = 0
  case neg =>
    obtain ⟨v,l⟩ := ne (left_ne_zero_of_mul q : A.P t ≠ 0)
    have r := (ne (right_ne_zero_of_mul q : B.P t ≠ 0)).2
    exact ⟨by rw [l.1,r.1,max_self],⟨t,Or.inl l,Or.inl r⟩,Or.inl (Or.inl (l.1.symm ▸ v))⟩
  have ss : A.S t * B.S t ≠ 0 := by simpa [K,h,h',q] using hk
  obtain ⟨v,l,hl⟩ := ne (left_ne_zero_of_mul ss : A.S t ≠ 0)
  obtain ⟨r,hr⟩ := (ne (right_ne_zero_of_mul ss : B.S t ≠ 0)).2
  obtain ⟨z,u,w⟩ := exists_between (lt_min hl hr)
  refine ⟨by rw [l,r,max_self],⟨z,Or.inr ⟨l.trans_lt u,(lt_min_iff.mp w).1⟩,Or.inr
    ⟨r.trans_lt u,(lt_min_iff.mp w).2⟩⟩,Or.inl ?_⟩
  unfold positive
  rw [l]
  exact v.lt_or_eq.imp_right fun e => ⟨e.symm,hl⟩


theorem sum_K_le (T : Finset ℝ) : ∑ t ∈ T, A.K B t ≤ 1 := by
  by_cases m : max A.lo B.lo ∈ T
  · rw [sum_eq_single_of_mem _ m]
    · exact A.K_le B _
    · intro t _ h
      exact not_ne_iff.mp fun n => h (A.K_witness B n).1.symm
  · rw [sum_eq_zero (fun t ht => not_ne_iff.mp fun n => m ((A.K_witness B n).1.symm ▸ ht))]
    exact zero_le_one

theorem sum_K_witness {T : Finset ℝ} (h : ∑ t ∈ T, A.K B t ≠ 0) :
    A.meets B ∧ (∀ s, A.has s → B.has s → 0 < s) := by
  obtain ⟨t,_,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨_,m,p⟩ := A.K_witness B hn
  refine ⟨m,fun s u v => ?_⟩
  exact p.elim (fun a => A.positive_has a u) (fun b => B.positive_has b v)

theorem meets_flip : A.flip.meets B.flip ↔ A.meets B := by
  constructor
  · rintro ⟨t,u,v⟩
    exact ⟨-t,(A.flip_has _).mp u,(B.flip_has _).mp v⟩
  · rintro ⟨t,u,v⟩
    exact ⟨-t,by simpa [flip_has] using u,by simpa [flip_has] using v⟩

theorem pair_count (T : Finset ℝ) :
    A.C * B.C + (∑ t ∈ T, A.K B t) + (∑ t ∈ T, A.flip.K B.flip t) ≤
      ind (A.meets B) := by
  have z (h : ¬ (A.has 0 ∧ B.has 0)) : A.C * B.C = 0 := by
    by_cases a : A.has 0
    · simp [C,show ¬ B.has 0 from fun b => h ⟨a,b⟩]
    simp [C,a]
  by_cases p : ∑ t ∈ T, A.K B t = 0
  · by_cases q : ∑ t ∈ T, A.flip.K B.flip t = 0
    · by_cases h : A.has 0 ∧ B.has 0
      · have m : A.meets B := ⟨0,h⟩
        simp [C,p,q,m,h.1,h.2,ind]
      simpa [p,q,z h] using ind_nn (A.meets B)
    obtain ⟨m,u⟩ := A.flip.sum_K_witness B.flip q
    have h : ¬ (A.has 0 ∧ B.has 0) := by
      rintro ⟨l,r⟩
      exact (lt_irrefl 0) (u 0 (by simpa [flip_has] using l) (by simpa [flip_has] using r))
    simpa [p,z h,(A.meets_flip B).mp m] using A.flip.sum_K_le B.flip T
  obtain ⟨m,u⟩ := A.sum_K_witness B p
  have h : ¬ (A.has 0 ∧ B.has 0) := fun ⟨l,r⟩ => (lt_irrefl 0) (u 0 l r)
  have q : ∑ t ∈ T, A.flip.K B.flip t = 0 := by
    by_contra q
    obtain ⟨⟨s,l,r⟩,v⟩ := A.flip.sum_K_witness B.flip q
    have hs := v s l r
    have hn := u (-s) ((A.flip_has _).mp l) ((B.flip_has _).mp r)
    linarith
  simpa [q,z h,m] using A.sum_K_le B T

end Window
end Kalai.Fiber

