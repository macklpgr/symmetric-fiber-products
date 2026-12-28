import Kalai.FiberWindow

/-! A one-dimensional estimate for symmetric families of intervals and points. -/

noncomputable section
namespace Kalai.Fiber
open Finset
open scoped Classical

structure Family (ι : Type*) [Fintype ι] where
  w : ι → Window
  opp : ι ≃ ι
  rev : ∀ i, w (opp i) = (w i).flip
  tangent : ∑ i, ind ((w i).point 0) ≤ ∑ i, (w i).S 0

namespace Family
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (A : Family ι) (B : Family κ)

def X (t : ℝ) := ∑ i, (A.w i).X t
def P (t : ℝ) := ∑ i, (A.w i).P t
def S (t : ℝ) := ∑ i, (A.w i).S t
def M (t : ℝ) := ∑ i, (A.w i).M t
def C := ∑ i, (A.w i).C
def K (t : ℝ) := A.X t * B.M t + B.X t * A.M t + A.P t * B.P t + A.S t * B.S t
def count := ∑ i, ∑ j, ind ((A.w i).meets (B.w j))
def prefixMass (T : Finset ℝ) := A.C + 2 * ∑ t ∈ T, A.M t
def slab (t : ℝ) := (∑ i, ind ((A.w i).hits t)) + 2 * ∑ i, ind ((A.w i).has t)
def grid := (univ.image fun i => (A.w i).lo).filter fun x => 0 ≤ x

structure Bound (a : ℝ) : Prop where
  nn : 0 ≤ a
  zero : a ≤ 3 * A.C
  pos : ∀ t : ℝ, 0 < t → a ≤ A.slab t
  top : a ≤ Fintype.card ι

theorem X_nn (t : ℝ) : 0 ≤ A.X t := sum_nonneg fun _ _ => ind_nn _
theorem P_nn (t : ℝ) : 0 ≤ A.P t := sum_nonneg fun _ _ => ind_nn _
theorem S_nn (t : ℝ) : 0 ≤ A.S t := sum_nonneg fun _ _ => ind_nn _
theorem M_nn (t : ℝ) : 0 ≤ A.M t := sum_nonneg fun i _ => (A.w i).M_nonneg t
theorem C_nn : 0 ≤ A.C := sum_nonneg fun _ _ => ind_nn _
theorem M_eq (t : ℝ) : A.M t = A.P t + A.S t := by
  simp [M,P,S,Window.M,sum_add_distrib]

theorem C_le : A.C ≤ A.X 0 + A.S 0 := by
  refine le_trans ?_ (add_le_add (le_refl _) A.tangent)
  unfold C X
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : (A.w i).has 0
  · rcases h with h|h
    · have m : ¬ (A.w i).through 0 := fun k => k.1.ne h.1
      simp [Window.C,Window.X,Window.has,h,m]
    have m : ¬ (A.w i).point 0 := fun k => h.1.ne k.1
    simp [Window.C,Window.X,Window.has,h,m]
  simpa [Window.C,h,Window.X] using add_nonneg (ind_nn ((A.w i).through 0))
    (ind_nn ((A.w i).point 0))

theorem prefixMass_eq (T : Finset ℝ) :
    A.prefixMass T = ∑ i, ((A.w i).C +
      ind ((A.w i).lo ∈ T ∧ (A.w i).positive) +
      ind ((A.w i).flip.lo ∈ T ∧ (A.w i).flip.positive)) := by
  have e := A.opp.sum_comp fun i => ind ((A.w i).lo ∈ T ∧ (A.w i).positive)
  simp only [A.rev] at e
  unfold prefixMass M C
  rw [sum_comm (s := T)]
  simp_rw [Window.sum_M, sum_add_distrib]
  rw [e]
  ring

theorem lo_mem {T : Finset ℝ} (hT : A.grid ⊆ T)
    {i : ι} (h : (A.w i).positive) : (A.w i).lo ∈ T := by
  apply hT
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h.elim
    (fun k => k.le) (fun k => k.1.ge)⟩

theorem flip_mem {T : Finset ℝ} (hT : A.grid ⊆ T)
    {i : ι} (h : (A.w i).flip.positive) : (A.w i).flip.lo ∈ T := by
  rw [← A.rev] at h ⊢
  exact A.lo_mem hT h


theorem mass_all {T : Finset ℝ} (hT : A.grid ⊆ T) :
    A.prefixMass T = Fintype.card ι := by
  rw [A.prefixMass_eq]
  calc
    _ = ∑ _i : ι, (1 : ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [show ((A.w i).lo ∈ T ∧ (A.w i).positive) = (A.w i).positive by
        exact propext ⟨And.right, fun h => ⟨A.lo_mem hT h,h⟩⟩,
        show ((A.w i).flip.lo ∈ T ∧ (A.w i).flip.positive) = (A.w i).flip.positive by
        exact propext ⟨And.right, fun h => ⟨A.flip_mem hT h,h⟩⟩]
      exact (A.w i).trichotomy_ind
    _ = _ := by simp

theorem mass_lt {T : Finset ℝ} (hT : A.grid ⊆ T) {t : ℝ} (ht : 0 < t) :
    A.prefixMass (T.filter fun s => s < t) = ∑ i, ind ((A.w i).hits t) := by
  rw [A.prefixMass_eq]
  apply sum_congr rfl
  intro i _
  have aux {s : ℝ} {p : Prop} (h : p → s ∈ T) :
      (s ∈ T.filter (· < t) ∧ p) = (s < t ∧ p) := by
    simp only [mem_filter]
    exact propext ⟨fun ⟨a,b⟩ => ⟨a.2,b⟩, fun ⟨a,b⟩ => ⟨⟨h b,a⟩,b⟩⟩
  rw [aux (A.lo_mem hT),aux (A.flip_mem hT)]
  exact (A.w i).strip ht

theorem mass_le {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) :
    A.prefixMass (T.filter fun s => s ≤ t) =
      A.prefixMass (T.filter fun s => s < t) + 2 * A.M t := by
  have eq : T.filter (· ≤ t) = insert t (T.filter (· < t)) := by
    ext x
    simp only [mem_filter,mem_insert]
    exact ⟨fun ⟨a,b⟩ => b.eq_or_lt.imp_right (fun j => ⟨a,j⟩),
      fun h => h.elim (fun e => e.symm ▸ ⟨ht,le_rfl⟩) (fun r => ⟨r.1,r.2.le⟩)⟩
  unfold prefixMass
  rw [eq,sum_insert (by simp)]
  ring

theorem cost_pos {T : Finset ℝ} (hT : A.grid ⊆ T) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : A.Bound a) :
    cost a (A.prefixMass (T.filter fun s => s < t)) ≤ A.X t + A.P t := by
  have h := ha.pos t ht
  unfold slab at h
  simp_rw [Window.has_price _ ht, sum_add_distrib] at h
  rw [A.mass_lt hT ht]
  apply max_le _ (add_nonneg (A.X_nn _) (A.P_nn _))
  unfold X P
  linarith


theorem cost_zero {a : ℝ} (ha : A.Bound a) : cost a A.C ≤ A.X 0 + A.S 0 :=
  (max_le (show (a - A.C)/2 ≤ A.C by linarith [ha.zero]) A.C_nn).trans A.C_le

theorem P_zero : A.P 0 = 0 := by simp [P,Window.P]

theorem charge {T : Finset ℝ} (hT : A.grid ⊆ T) (kT : B.grid ⊆ T)
    (nonneg : ∀ t ∈ T, 0 ≤ t) {t : ℝ} (ht : t ∈ T)
    {a b : ℝ} (ha : A.Bound a) (hb : B.Bound b) :
    cost a (A.prefixMass (T.filter fun s => s < t)) *
        cost b (B.prefixMass (T.filter fun s => s < t)) -
      cost a (A.prefixMass (T.filter fun s => s ≤ t)) *
        cost b (B.prefixMass (T.filter fun s => s ≤ t)) ≤ A.K B t := by
  rw [A.mass_le ht,B.mass_le ht,cost_step _ _ (A.M_nn _),cost_step _ _ (B.M_nn _)]
  change saving _ _ _ _ ≤ _
  unfold K
  rw [A.M_eq,B.M_eq]
  rcases (nonneg _ ht).eq_or_lt with eq|pos
  · subst t
    have e : T.filter (· < 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact (not_lt.mpr (nonneg x (mem_filter.mp hx).1)) (mem_filter.mp hx).2
    simp only [e,prefixMass,sum_empty,mul_zero,add_zero,A.P_zero,B.P_zero,zero_add]
    exact saving_zero (le_max_right _ _) (le_max_right _ _) (A.X_nn _) (B.X_nn _)
      (A.S_nn _) (B.S_nn _) (A.cost_zero ha) (B.cost_zero hb)
  exact saving_pos (le_max_right _ _) (le_max_right _ _) (A.X_nn _) (B.X_nn _)
    (A.P_nn _) (B.P_nn _) (A.S_nn _) (B.S_nn _)
    (A.cost_pos hT pos ha) (B.cost_pos kT pos hb)

theorem charge_sum {T : Finset ℝ} (hT : A.grid ⊆ T) (kT : B.grid ⊆ T)
    (nonneg : ∀ t ∈ T, 0 ≤ t)
    {a b : ℝ} (ha : A.Bound a) (hb : B.Bound b) :
    cost a A.C * cost b B.C ≤ ∑ t ∈ T, A.K B t := by
  have h := sum_le_sum fun t ht => A.charge B hT kT nonneg ht ha hb
  let V (U : Finset ℝ) := cost a (A.prefixMass U) * cost b (B.prefixMass U)
  have e : V ∅ = cost a A.C * cost b B.C := by simp [V,prefixMass]
  have z : V T = 0 := by
    have c : cost a (A.prefixMass T) = 0 := by
      rw [A.mass_all hT, cost,max_eq_right (by linarith [ha.top])]
    simp [V,c]
  rw [← e,← sub_zero (V ∅),← z,← telescope]
  exact h


theorem K_sum (t : ℝ) : ∑ i, ∑ j, (A.w i).K (B.w j) t = A.K B t := by
  unfold K X M P S Window.K
  simp_rw [sum_add_distrib]
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]

theorem reverse_sum (f : Window → Window → ℝ) :
    (∑ i, ∑ j, f (A.w i).flip (B.w j).flip) = ∑ i, ∑ j, f (A.w i) (B.w j) := by
  simp_rw [← A.rev, ← B.rev]
  exact (A.opp.sum_comp (fun i => ∑ j, f (A.w i) (B.w (B.opp j)))).trans
    (sum_congr rfl fun i _ => B.opp.sum_comp (fun j => f (A.w i) (B.w j)))

theorem total (T : Finset ℝ) :
    A.C * B.C + 2 * ∑ t ∈ T, A.K B t ≤ A.count B := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    (A.w i).pair_count (B.w j) T
  have e : ∑ i, ∑ j, ∑ t ∈ T, (A.w i).K (B.w j) t = ∑ t ∈ T, A.K B t := by
    simp_rw [sum_comm (s := univ) (t := T)]
    simp_rw [A.K_sum B]
  simp only [sum_add_distrib] at h
  rw [A.reverse_sum B (fun x y => ∑ t ∈ T, x.K y t), e] at h
  simp_rw [← mul_sum,← sum_mul] at h
  unfold C count
  linarith


/-- The sweep retains the entire contribution at level zero. -/
theorem count_strong {a b : ℝ} (ha : A.Bound a) (hb : B.Bound b) :
    A.C * B.C + 2 * cost a A.C * cost b B.C ≤ A.count B := by
  let T := A.grid ∪ B.grid
  have nn : ∀ x ∈ T, 0 ≤ x := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).2
  have h := A.charge_sum B (show A.grid ⊆ T from subset_union_left)
    subset_union_right nn ha hb
  rw [mul_assoc]
  exact le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (by norm_num)))
    (A.total B T)

/-- A lower bound for the number of pairs meeting on a line. -/
theorem count_mul {a b : ℝ} (ha : A.Bound a) (hb : B.Bound b) :
    a*b ≤ 3 * A.count B := by
  refine (finish ha.nn hb.nn ha.zero hb.zero).trans ?_
  exact mul_le_mul_of_nonneg_left (A.count_strong B ha hb) (by norm_num)

end Family
end Kalai.Fiber

