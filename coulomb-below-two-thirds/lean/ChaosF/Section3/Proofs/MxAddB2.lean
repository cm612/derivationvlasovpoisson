module

public import ChaosF.Section3.Proofs.MxAddB1
public import ChaosF.Section3.Proofs.MkSparse
public import ChaosF.Section3.Proofs.SparseMeas
public import ChaosF.Section3.Proofs.MxInt
public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the summation (FILE MxAddB2, prefix `mxe_`)

The pointwise bound of `-pairDiff` of one application and its integrability. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

/-- The test of one source with the parameters of the application. -/
noncomputable def mxe_k (G : mxe_Fun) (x : mx_Par N) : Phase → ℝ :=
  fun z => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2

/-- The family of the additional test, for an abstract test `G`. -/
noncomputable def mxe_fam (G : mxe_Fun) (x : mx_Par N) : ℝ → Phase → ℝ :=
  mx_fam x.J (mxe_k G x) x.tau x.X x.V

/-- The velocity gradient of the test of the source `j` at the particle `e`. -/
noncomputable def mxe_D (G : mxe_Fun) (x : mx_Par N) (u : ℝ) (e j : Fin N) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun w => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u e j) w) (x.vr u e j)

/-- The pair force. -/
noncomputable def mxe_Fv (x : mx_Par N) (u : ℝ) (i l : Fin N) : Pos :=
  charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1)

lemma mxe_pairDiff_eq (G : mxe_Fun) (x : mx_Par N)
    (hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_k G x)) (u : ℝ) :
    x.pairDiff (mxe_fam G x) u = ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
      ∑ j ∈ x.J.filter (fun j => u < x.tau j), (mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l)) := by
  have hd : Differentiable ℝ (mxe_k G x) := hk.differentiable (by simp)
  have h1 : ∀ e : Fin N, ∀ w : Pos, Work.Ag (mxe_fam G x) u (x.D.γ u e).1 (x.D.γ u e).2 w =
      ∑ j ∈ x.J.filter (fun j => u < x.tau j), mxe_D G x u e j w := by
    intro e w
    unfold mxe_fam
    rw [mx_fam_Ag x.J (mxe_k G x) hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (mx_fd_snd hd _ _ w).symm
  unfold mx_Par.pairDiff
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  show Work.Ag (mxe_fam G x) u (x.D.γ u i).1 (x.D.γ u i).2 (mxe_Fv x u i l) -
      Work.Ag (mxe_fam G x) u (x.D.γ u l).1 (x.D.γ u l).2 (mxe_Fv x u i l) = _
  rw [h1, h1, Finset.sum_sub_distrib]

/-- Integrability of `pairDiff` of the family. -/
lemma mxe_pairDiff_int (G : mxe_Fun) (x : mx_Par N)
    (hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_k G x)) (ht0 : 0 ≤ x.t)
    (hX : ∀ j, ContinuousOn (fun u => x.X j u) (Icc 0 x.t))
    (hV : ∀ j, ContinuousOn (fun u => x.V j u) (Icc 0 x.t))
    (hg1 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t))
    (hg2 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).2) (Icc 0 x.t))
    (hF : ∀ i l, ContinuousOn (fun u => mxe_Fv x u i l) (Icc 0 x.t)) :
    IntervalIntegrable (x.pairDiff (mxe_fam G x)) volume 0 x.t := by
  have hd : Differentiable ℝ (mxe_k G x) := hk.differentiable (by simp)
  have hfd : Continuous (fderiv ℝ (mxe_k G x)) := hk.continuous_fderiv (by simp)
  have hterm : ∀ e j i l : Fin N, ContinuousOn (fun u => mxe_D G x u e j (mxe_Fv x u i l)) (Icc 0 x.t) := by
    intro e j i l
    have e1 : (fun u => mxe_D G x u e j (mxe_Fv x u i l)) =
        fun u => fderiv ℝ (mxe_k G x) (x.xr u e j, x.vr u e j) (0, mxe_Fv x u i l) := by
      funext u
      exact mx_fd_snd hd _ _ _
    rw [e1]
    have hp : ContinuousOn (fun u => (x.xr u e j, x.vr u e j)) (Icc 0 x.t) :=
      ((hg1 e).sub (hX j)).prodMk ((hg2 e).sub (hV j))
    exact (hfd.comp_continuousOn hp).clm_apply (continuousOn_const.prodMk (hF i l))
  set Q : ℝ → Fin N → Fin N → Fin N → ℝ := fun u i l j =>
    if x.H.entry x.D i ≤ u then (if x.H.entry x.D l ≤ u then (if i < l then (if u < x.tau j then
      mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l) else 0) else 0) else 0) else 0 with hQ
  have e : x.pairDiff (mxe_fam G x) = fun u => ∑ i ∈ x.A, ∑ l ∈ x.A, ∑ j ∈ x.J, Q u i l j := by
    funext u
    rw [mxe_pairDiff_eq G x hk u]
    unfold mx_Par.B Sparse.members
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : x.H.entry x.D l ≤ u
      · by_cases hil : i < l
        · simp only [hQ, if_pos hi, if_pos hl, if_pos hil, if_pos (And.intro hl hil), Finset.sum_filter]
        · simp [hQ, hil]
      · simp [hQ, hl]
    · exact (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ => by simp [hQ, hi]).symm
  have hQint : ∀ i l j, IntervalIntegrable (fun u => Q u i l j) volume 0 x.t := by
    intro i l j
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    have hc : IntegrableOn (fun u => mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l))
        (Icc 0 x.t) volume := ((hterm i j i l).sub (hterm l j i l)).integrableOn_Icc
    have hS : MeasurableSet {u : ℝ | x.H.entry x.D i ≤ u ∧ x.H.entry x.D l ≤ u ∧ i < l ∧ u < x.tau j} := by
      refine (measurableSet_le measurable_const measurable_id).inter
        ((measurableSet_le measurable_const measurable_id).inter
          ((MeasurableSet.const (i < l)).inter (measurableSet_lt measurable_id measurable_const)))
    have h2 := hc.indicator hS
    refine h2.congr_fun (fun u _ => ?_) measurableSet_Icc
    simp only [Set.indicator, mem_setOf_eq, hQ]
    by_cases h1 : x.H.entry x.D i ≤ u
    · by_cases h2' : x.H.entry x.D l ≤ u
      · by_cases h3 : i < l
        · by_cases h4 : u < x.tau j <;> simp [h1, h2', h3, h4]
        · simp [h3]
      · simp [h2']
    · simp [h1]
  rw [e]
  have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → ℝ), (∀ i ∈ s, IntervalIntegrable (f i) volume 0 x.t) →
      IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 x.t := by
    intro s f h
    have h2 := IntervalIntegrable.sum s h
    have e : (∑ i ∈ s, f i) = fun u => ∑ i ∈ s, f i u := by
      funext u; simp
    rwa [e] at h2
  exact hsum _ _ fun i _ => hsum _ _ fun l _ => hsum _ _ fun j _ => hQint i l j

/-- Each unordered pair once, both orientations, is at most the full double sum. -/
lemma mxe_sum_pairs (s : Finset (Fin N)) (g : Fin N → Fin N → ℝ) (hg : ∀ e f, 0 ≤ g e f) :
    ∑ i ∈ s, ∑ l ∈ s.filter (fun l => i < l), (g i l + g l i) ≤ ∑ e ∈ s, ∑ f ∈ s, g e f := by
  have h1 : ∑ i ∈ s, ∑ l ∈ s.filter (fun l => i < l), (g i l + g l i) =
      (∑ i ∈ s, ∑ l ∈ s, if i < l then g i l else 0) + ∑ i ∈ s, ∑ l ∈ s, if i < l then g l i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have h2 : (∑ i ∈ s, ∑ l ∈ s, if i < l then g l i else 0) = ∑ i ∈ s, ∑ l ∈ s, if l < i then g i l else 0 :=
    Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have := hg i l
  split_ifs with a b b
  · exact absurd (a.trans b) (lt_irrefl _)
  all_goals linarith

/-- A symmetric nonnegative function vanishing on the diagonal: the double sum is twice the sum over `e < f`. -/
lemma mxe_sum_symm (s : Finset (Fin N)) (g : Fin N → Fin N → ℝ) (hsymm : ∀ e f, g e f = g f e) (h0 : ∀ e, g e e = 0) :
    ∑ e ∈ s, ∑ f ∈ s, g e f = 2 * ∑ e ∈ s, ∑ f ∈ s, if e < f then g e f else 0 := by
  have h1 : ∑ e ∈ s, ∑ f ∈ s, g e f =
      (∑ e ∈ s, ∑ f ∈ s, if e < f then g e f else 0) + ∑ e ∈ s, ∑ f ∈ s, if f < e then g e f else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rcases lt_trichotomy e f with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h; simp [h0]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
  have h2 : (∑ e ∈ s, ∑ f ∈ s, if f < e then g e f else 0) = ∑ e ∈ s, ∑ f ∈ s, if e < f then g e f else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hsymm]
  rw [h1, h2, two_mul]

/-- **The summation**: the two parts of the pair bounds, summed over the pairs and the sources. `W j` is the presence of the source,
`R e f j = [act] ([near] S e j + Q e f)`. -/
lemma mxe_sum_bound (A B J J' : Finset (Fin N)) (hBA : B ⊆ A) (hJ : J' ⊆ J)
    (Δ : Fin N → Fin N → Fin N → ℝ) (act : Fin N → Fin N → Prop) [∀ e j, Decidable (act e j)]
    (near : Fin N → Fin N → Fin N → Prop) [∀ e f j, Decidable (near e f j)]
    (S : Fin N → Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (Y : Fin N → Fin N → ℝ) (Γ : Fin N → Fin N → ℝ)
    (c₁ n₁ d : ℝ) (hc₁ : 0 ≤ c₁) (hd : 0 ≤ d) (hn : 0 ≤ n₁)
    (hS : ∀ e j, 0 ≤ S e j) (hQ : ∀ e f, 0 ≤ Q e f) (hQs : ∀ e f, Q e f = Q f e) (hQ0 : ∀ e, Q e e = 0)
    (hY : ∀ e j, 0 ≤ Y e j)
    (hpair : ∀ i ∈ B, ∀ l ∈ B, ∀ j ∈ J', Δ i l j ≤
      (if act i j then (if near i l j then S i j else 0) + Q i l else 0) +
        (if act l j then (if near l i j then S l j else 0) + Q l i else 0))
    (hcard : ∀ e ∈ B, ∀ j ∈ J', act e j →
      ((B.filter fun f => near e f j).card : ℝ) * S e j ≤ c₁ * (Y e j + d * Γ e j))
    (hact : ∀ e ∈ B, ((J'.filter fun j => act e j).card : ℝ) ≤ n₁)
    (hΓs : ∀ e ∈ B, ∑ j ∈ J', (if act e j then Γ e j else 0) ≤ n₁) :
    ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), ∑ j ∈ J', Δ i l j ≤
      c₁ * ((∑ e ∈ B, ∑ j ∈ J, Y e j) + d * (B.card * n₁)) +
        n₁ * (2 * ∑ e ∈ A, ∑ f ∈ A, if e < f then Q e f else 0) := by
  set R : Fin N → Fin N → Fin N → ℝ := fun e f j =>
    if act e j then (if near e f j then S e j else 0) + Q e f else 0 with hR
  have hR0 : ∀ e f j, 0 ≤ R e f j := by
    intro e f j
    simp only [hR]
    split_ifs
    · exact add_nonneg (hS _ _) (hQ _ _)
    · exact add_nonneg le_rfl (hQ _ _)
    · exact le_rfl
  have h1 : ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), ∑ j ∈ J', Δ i l j ≤
      ∑ e ∈ B, ∑ f ∈ B, ∑ j ∈ J', R e f j := by
    refine le_trans ?_ (mxe_sum_pairs B (fun e f => ∑ j ∈ J', R e f j)
      (fun e f => Finset.sum_nonneg fun j _ => hR0 e f j))
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => hpair i hi l (Finset.mem_of_mem_filter l hl) j hj
  have h2 : ∑ e ∈ B, ∑ f ∈ B, ∑ j ∈ J', R e f j =
      (∑ e ∈ B, ∑ j ∈ J', if act e j then ((B.filter fun f => near e f j).card : ℝ) * S e j else 0) +
        ∑ e ∈ B, ∑ f ∈ B, ((J'.filter fun j => act e j).card : ℝ) * Q e f := by
    have hsplit : ∀ e f j, R e f j =
        (if act e j then (if near e f j then S e j else 0) else 0) + (if act e j then Q e f else 0) := by
      intro e f j
      simp only [hR]
      split_ifs <;> simp
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ e ∈ B, ∑ j ∈ J', if act e j then ((B.filter fun f => near e f j).card : ℝ) * S e j else 0) ≤
      c₁ * ((∑ e ∈ B, ∑ j ∈ J, Y e j) + d * (B.card * n₁)) := by
    have hstep : ∀ e ∈ B, (∑ j ∈ J', if act e j then ((B.filter fun f => near e f j).card : ℝ) * S e j else 0) ≤
        c₁ * ((∑ j ∈ J, Y e j) + d * n₁) := by
      intro e he
      have ha : (∑ j ∈ J', if act e j then ((B.filter fun f => near e f j).card : ℝ) * S e j else 0) ≤
          ∑ j ∈ J', c₁ * (Y e j + d * (if act e j then Γ e j else 0)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with h
        · exact hcard e he j hj h
        · rw [mul_zero, add_zero]; exact mul_nonneg hc₁ (hY _ _)
      refine ha.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left (hΓs e he) hd)) hc₁
      exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ => hY _ _
    refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h4 : (∑ e ∈ B, ∑ f ∈ B, ((J'.filter fun j => act e j).card : ℝ) * Q e f) ≤
      n₁ * (2 * ∑ e ∈ A, ∑ f ∈ A, if e < f then Q e f else 0) := by
    have ha : (∑ e ∈ B, ∑ f ∈ B, ((J'.filter fun j => act e j).card : ℝ) * Q e f) ≤
        n₁ * ∑ e ∈ B, ∑ f ∈ B, Q e f := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (hact e he) (hQ _ _)
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [← mxe_sum_symm A Q hQs hQ0]
    refine (Finset.sum_le_sum fun e _ => Finset.sum_le_sum_of_subset_of_nonneg hBA fun f _ _ => hQ _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hBA fun e _ _ => Finset.sum_nonneg fun f _ => hQ _ _
  rw [h2] at h1
  exact h1.trans (add_le_add h3 h4)

end ChaosF.Proofs
