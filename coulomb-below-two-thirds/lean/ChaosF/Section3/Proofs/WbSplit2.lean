module

public import ChaosF.Section3.Proofs.WbSplit
public import ChaosF.Section3.Proofs.CpPC

/-! # Part F, Section 3: the splitting of the score work (FILE WbSplit2, prefix `wb_`)

`wb_split`: for a pair `i, l` the inner product of the force with the velocity gradients splits as
`(A_g(x_l,v_i) - A_g(x_l,v_l)) F + (A_g(x_i,v_i) - A_g(x_l,v_i)) F`.  The first term is the integrand
of `𝒵_v`; the second is bounded by `M ‖x_i - x_l‖ ‖F‖ ≤ 4 M s² μ(‖x_i - x_l‖/ε)`, paid by the price
of the pairs (`wb_price`).  Integrability comes from piecewise continuity (`cp_PC`) on the pieces of
`Test.time`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Filter Topology
open ChaosF ChaosF.Work
open Classical

theorem wb_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

theorem wb_pr_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ coreProfile ζ t := by
  unfold coreProfile
  have h1 := hζ.mem_Icc t ht
  exact add_nonneg (mul_nonneg h1.1 (Real.rpow_nonneg ht _))
    (mul_nonneg (by linarith [h1.2]) (Real.rpow_nonneg ht _))

/-- The profile estimate `r g(r) ≤ 4/(1+r)`. -/
theorem wb_rg_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) :
    r * coreProfile ζ r ≤ 4 * (1 + r)⁻¹ := by
  have hσ : 0 ≤ 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  have hz := hζ.mem_Icc r hr.le
  have hz0 : 0 ≤ ζ r := hz.1
  have hz1 : ζ r ≤ 1 := hz.2
  have hsq : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  unfold coreProfile
  rw [hsq]
  have hw : (1 + r) * (1 + r)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hwpos : 0 < (1 + r)⁻¹ := inv_pos.2 (by linarith)
  rcases le_total r 1 with h1 | h1
  · have ha0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
    have ha1 : r ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hr.le h1 hσ
    have hp : r * r ^ (1 - sigmaStar) ≤ 1 := by
      have := mul_le_mul h1 ha1 ha0 zero_le_one
      linarith
    have hw2 : 1 / 2 ≤ (1 + r)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by linarith)]
      linarith
    rcases le_total r (3 / 4) with h2 | h2
    · rw [hζ.one_of_le r hr.le h2]
      nlinarith
    · have hX : r * (r ^ 2)⁻¹ ≤ 4 / 3 := by
        have hrr : r * (r ^ 2)⁻¹ = r⁻¹ := by field_simp
        rw [hrr, inv_le_comm₀ hr (by norm_num)]
        linarith
      have A1 : ζ r * (r * r ^ (1 - sigmaStar)) ≤ ζ r := mul_le_of_le_one_right hz.1 hp
      have A2 : (1 - ζ r) * (r * (r ^ 2)⁻¹) ≤ (1 - ζ r) * (4 / 3) :=
        mul_le_mul_of_nonneg_left hX (by linarith)
      have key : r * (ζ r * r ^ (1 - sigmaStar) + (1 - ζ r) * (r ^ 2)⁻¹) =
          ζ r * (r * r ^ (1 - sigmaStar)) + (1 - ζ r) * (r * (r ^ 2)⁻¹) := by ring
      rw [key]
      nlinarith
  · have hz0 : ζ r = 0 := hζ.zero_of_ge r h1
    rw [hz0]
    have key : r * (0 * r ^ (1 - sigmaStar) + (1 - 0) * (r ^ 2)⁻¹) = 1 / r := by
      rw [zero_mul, zero_add, sub_zero, one_mul]
      field_simp
    rw [key]
    have hm : 1 / r ≤ 4 / (1 + r) := by
      rw [div_le_div_iff₀ hr (by linarith)]
      linarith
    have : 4 / (1 + r) = 4 * (1 + r)⁻¹ := by ring
    linarith

theorem wb_pair_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (y : Pos) :
    ‖c • coreForce ζ ε y‖ * ‖y‖ ≤ 4 * (c / ε) * Sparse.mu (‖y‖ / ε) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : ‖c • coreForce ζ ε 0‖ * ‖(0 : Pos)‖ = 0 := by simp [coreForce]
    rw [h0]
    unfold Sparse.mu
    apply mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hc hε.le))
    exact inv_nonneg.2 (by have := div_nonneg (norm_nonneg (0 : Pos)) hε.le; linarith)
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hr : 0 < ‖y‖ / ε := div_pos hn hε
    have hcf : coreForce ζ ε y = (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y) := by
      unfold coreForce
      rw [if_neg hy]
    have hg0 : 0 ≤ coreProfile ζ (‖y‖ / ε) := wb_pr_nonneg hζ hr.le
    have hk : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε) := mul_nonneg (Real.rpow_nonneg hε.le _) hg0
    have hnorm : ‖c • coreForce ζ ε y‖ = c * (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) := by
      rw [hcf]
      simp only [norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg hc, Real.norm_of_nonneg hk,
        inv_mul_cancel₀ hn.ne', mul_one]
    have hpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
    have heq : c * (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) * ‖y‖ =
        (c / ε) * ((‖y‖ / ε) * coreProfile ζ (‖y‖ / ε)) := by
      rw [hpow]
      field_simp
    have hrg := wb_rg_le hζ hr
    rw [hnorm, heq]
    unfold Sparse.mu
    have := mul_le_mul_of_nonneg_left hrg (div_nonneg hc hε.le)
    calc _ ≤ (c / ε) * (4 * (1 + ‖y‖ / ε)⁻¹) := this
      _ = 4 * (c / ε) * (1 + ‖y‖ / ε)⁻¹ := by ring

/-- Continuity of the core force away from the origin. -/
theorem wb_coreForce_contAt {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : x ≠ 0) : ContinuousAt (coreForce ζ ε) x := by
  have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
  have hζc : ContinuousAt ζ (‖x‖ / ε) := hζ.continuousAt (Ici_mem_nhds hr)
  have hg : ContinuousAt (coreProfile ζ) (‖x‖ / ε) := by
    unfold coreProfile
    refine ContinuousAt.add (ContinuousAt.mul hζc ?_) (ContinuousAt.mul (continuousAt_const.sub hζc) ?_)
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
  have hr' : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
  have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
    ContinuousAt.comp (f := fun y : Pos => ‖y‖ / ε) hg hr'
  have hcf : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
    (continuousAt_const.mul hprof).smul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  refine hcf.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce, hy]

theorem wb_F_cont {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε c : ℝ} (hε : 0 < ε) {S : Set ℝ}
    {x y : ℝ → Pos} (hx : ContinuousOn x S) (hy : ContinuousOn y S) (hne : ∀ u ∈ S, x u ≠ y u) :
    ContinuousOn (fun u => c • coreForce ζ ε (x u - y u)) S := by
  intro u hu
  have hc : ContinuousAt (coreForce ζ ε) (x u - y u) :=
    wb_coreForce_contAt hζ hε (sub_ne_zero.2 (hne u hu))
  have hcs : ContinuousWithinAt (fun u => x u - y u) S u := (hx u hu).sub (hy u hu)
  exact (ContinuousAt.comp_continuousWithinAt (f := fun u => x u - y u) hc hcs).const_smul c

/-- Chain rule: the velocity derivative of `g(u, x, ·)` applied to `F` is the derivative of `g(u)` at `(x,v)` in direction `(0,F)`. -/
theorem wb_Ag_apply {g : ℝ → Phase → ℝ} {u : ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) (g u)) (x v F : Pos) :
    Work.Ag g u x v F = fderiv ℝ (g u) (x, v) (0, F) := by
  have hd : Differentiable ℝ (g u) := hs.differentiable (by simp)
  have h1 : HasFDerivAt (fun v : Pos => (x, v)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have e : Work.Ag g u x v = (fderiv ℝ (g u) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    unfold Work.Ag
    exact ((hd (x, v)).hasFDerivAt.comp v h1).fderiv
  rw [e]
  rfl

/-- The inner product of a force with a velocity gradient. -/
theorem wb_inner_grad (g : ℝ → Phase → ℝ) (u : ℝ) (z : Phase) (F : Pos) :
    inner ℝ F (wb_grad g u z) = Work.Ag g u z.1 z.2 F := by
  unfold wb_grad gradient Work.Ag
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- A velocity derivative of a test function along a fixed force is piecewise continuous. -/
theorem wb_Ag_cp {g : ℝ → Phase → ℝ} {tf : ℝ} {J : Finset ℝ} (hg : Work.Test tf g J) (X V Fu : ℝ → Pos)
    (hX : ContinuousOn X (Icc 0 tf)) (hV : ContinuousOn V (Icc 0 tf)) (hF : ContinuousOn Fu (Icc 0 tf)) :
    cp_PC tf (fun u => Work.Ag g u (X u) (V u) (Fu u)) := by
  refine ⟨J, fun a b ha hab hb hd => ?_⟩
  obtain ⟨G, hG, hGe⟩ := hg.time 1 (by norm_num) a b ha hab hb hd
  have hsub : Icc a b ⊆ Icc 0 tf := Icc_subset_Icc ha hb
  have hmap : ContinuousOn (fun u : ℝ => ((u, (X u, V u)) : ℝ × Phase)) (Icc a b) :=
    continuousOn_id.prodMk ((hX.mono hsub).prodMk (hV.mono hsub))
  have hcont : ContinuousOn (fun u => G (u, (X u, V u))) (Icc a b) :=
    hG.continuousOn.comp hmap (fun u hu => ⟨hu, mem_univ _⟩)
  have hc1 : ContinuousOn (fun u => continuousMultilinearCurryFin1 ℝ Phase ℝ (G (u, (X u, V u))))
      (Icc a b) :=
    (continuousMultilinearCurryFin1 ℝ Phase ℝ).continuous.comp_continuousOn hcont
  have hc2 : ContinuousOn (fun u => ((0 : Pos), Fu u) : ℝ → Phase) (Icc a b) :=
    continuousOn_const.prodMk (hF.mono hsub)
  have hcl := hc1.clm_apply hc2
  refine ⟨fun u => continuousMultilinearCurryFin1 ℝ Phase ℝ (G (u, (X u, V u))) (0, Fu u), hcl,
    fun u hu => ?_⟩
  show Work.Ag g u (X u) (V u) (Fu u) = continuousMultilinearCurryFin1 ℝ Phase ℝ (G (u, (X u, V u))) (0, Fu u)
  rw [hGe u hu (X u, V u), continuousMultilinearCurryFin1_apply, wb_Ag_apply (hg.smooth u)]
  rw [iteratedFDeriv_one_apply]
  rfl

/-- The integrand of `𝒵_v` for the pair `(i,l)`. -/
noncomputable def wb_zv {N : ℕ} (ζ : ℝ → ℝ) (ε c : ℝ) (γ : ℝ → Config N) (g : ℝ → Phase → ℝ) (u : ℝ) (i l : Fin N) : ℝ :=
  Work.Ag g u (γ u l).1 (γ u i).2 (c • coreForce ζ ε ((γ u i).1 - (γ u l).1)) -
    Work.Ag g u (γ u l).1 (γ u l).2 (c • coreForce ζ ε ((γ u i).1 - (γ u l).1))

/-- The remainder `(A_g(x_i,v_i) - A_g(x_l,v_i)) F` of the splitting. -/
noncomputable def wb_sp {N : ℕ} (ζ : ℝ → ℝ) (ε c : ℝ) (γ : ℝ → Config N) (g : ℝ → Phase → ℝ) (u : ℝ) (i l : Fin N) : ℝ :=
  Work.Ag g u (γ u i).1 (γ u i).2 (c • coreForce ζ ε ((γ u i).1 - (γ u l).1)) -
    Work.Ag g u (γ u l).1 (γ u i).2 (c • coreForce ζ ε ((γ u i).1 - (γ u l).1))

theorem wb_piece_cp {N : ℕ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε c tf : ℝ} (hε : 0 < ε) {g : ℝ → Phase → ℝ} {J : Finset ℝ}
    (hg : Work.Test tf g J) (γ : ℝ → Config N) (hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf))
    (hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 tf))
    (hdist : ∀ i l, i ≠ l → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u l).1) (k j i l : Fin N) (hil : i ≠ l) :
    cp_PC tf (fun u => Work.Ag g u (γ u k).1 (γ u j).2 (c • coreForce ζ ε ((γ u i).1 - (γ u l).1))) :=
  wb_Ag_cp hg (fun u => (γ u k).1) (fun u => (γ u j).2) (fun u => c • coreForce ζ ε ((γ u i).1 - (γ u l).1))
    (hx k) (hv j) (wb_F_cont hζ.smooth.continuousOn hε (hx i) (hx l) (fun u hu => hdist i l hil u hu))

theorem wb_pc_ite_prop {E : Type*} [NormedAddCommGroup E] {t : ℝ} {f : ℝ → E} (P : Prop) [Decidable P]
    (hf : cp_PC t f) : cp_PC t (fun u => if P then f u else 0) := by
  by_cases hP : P
  · simpa [hP] using hf
  · simpa [hP] using cp_PC_const (t := t) (0 : E)

theorem wb_PC_pairs {N : ℕ} {t : ℝ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (K : Fin N → Fin N → ℝ → ℝ)
    (hK : ∀ i l, cp_PC t (K i l)) :
    cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then ∑ l ∈ A, if entry l ≤ u then K i l u else 0 else 0) :=
  cp_PC_sum A (fun i u => if entry i ≤ u then ∑ l ∈ A, if entry l ≤ u then K i l u else 0 else 0) fun i _ =>
    cp_PC_ite_le (entry i) (cp_PC_sum A (fun l u => if entry l ≤ u then K i l u else 0)
      fun l _ => cp_PC_ite_le (entry l) (hK i l))

theorem wb_mem_lt {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : ℝ) (K : Fin N → Fin N → ℝ) :
    ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l), K i l =
      ∑ i ∈ A, if entry i ≤ t then ∑ l ∈ A, if entry l ≤ t then (if i < l then K i l else 0) else 0 else 0 := by
  unfold Sparse.members
  simp only [Finset.sum_filter]

/-- Sums over the active pairs of a piecewise continuous family are interval integrable. -/
theorem wb_pairs_ii {N : ℕ} {tf : ℝ} (hT0 : 0 ≤ tf) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    {K : ℝ → Fin N → Fin N → ℝ} (hK : ∀ i l, cp_PC tf (fun u => if i < l then K u i l else 0)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), K u i l) volume 0 tf := by
  have e : (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), K u i l) =
      (fun u => ∑ i ∈ A, if entry i ≤ u then ∑ l ∈ A, if entry l ≤ u then
        (if i < l then K u i l else 0) else 0 else 0) :=
    funext fun u => wb_mem_lt A entry u (K u)
  rw [e]
  exact (wb_PC_pairs A entry (fun i l u => if i < l then K u i l else 0) hK).intervalIntegrable_of
    (le_refl 0) hT0 le_rfl

/-- The `𝒵_v` integrand of a pair is piecewise continuous when `i < l`. -/
theorem wb_zv_cp {N : ℕ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε c tf : ℝ} (hε : 0 < ε) {g : ℝ → Phase → ℝ} {J : Finset ℝ}
    (hg : Work.Test tf g J) (γ : ℝ → Config N) (hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf))
    (hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 tf))
    (hdist : ∀ i l, i ≠ l → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u l).1) (i l : Fin N) :
    cp_PC tf (fun u => if i < l then wb_zv ζ ε c γ g u i l else 0) := by
  by_cases hil : i < l
  · have h := cp_PC_sub (wb_piece_cp hζ hε (c := c) hg γ hx hv hdist l i i l (ne_of_lt hil))
      (wb_piece_cp hζ hε (c := c) hg γ hx hv hdist l l i l (ne_of_lt hil))
    simpa [hil, wb_zv] using h
  · have e : (fun u => if i < l then wb_zv ζ ε c γ g u i l else 0) = fun _ => (0 : ℝ) :=
      funext fun u => if_neg hil
    rw [e]
    exact cp_PC_const 0

/-- The spatial remainder of a pair is piecewise continuous when `i < l`. -/
theorem wb_sp_cp {N : ℕ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε c tf : ℝ} (hε : 0 < ε) {g : ℝ → Phase → ℝ} {J : Finset ℝ}
    (hg : Work.Test tf g J) (γ : ℝ → Config N) (hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf))
    (hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 tf))
    (hdist : ∀ i l, i ≠ l → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u l).1) (i l : Fin N) :
    cp_PC tf (fun u => if i < l then wb_sp ζ ε c γ g u i l else 0) := by
  by_cases hil : i < l
  · have h := cp_PC_sub (wb_piece_cp hζ hε (c := c) hg γ hx hv hdist i i i l (ne_of_lt hil))
      (wb_piece_cp hζ hε (c := c) hg γ hx hv hdist l i i l (ne_of_lt hil))
    simpa [hil, wb_sp] using h
  · have e : (fun u => if i < l then wb_sp ζ ε c γ g u i l else 0) = fun _ => (0 : ℝ) :=
      funext fun u => if_neg hil
    rw [e]
    exact cp_PC_const 0

/-- The pointwise bound of the spatial remainder by the price of the pair. -/
theorem wb_sp_bound {N : ℕ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε tf M : ℝ} (hε : 0 < ε) {γ : ℝ → Config N}
    {g : ℝ → Phase → ℝ} (hM : 0 ≤ M)
    (hLip : ∀ u ∈ Icc 0 tf, ∀ v x x' : Pos, ‖Work.Ag g u x v - Work.Ag g u x' v‖ ≤ M * ‖x - x'‖)
    (u : ℝ) (hu : u ∈ Icc 0 tf) (i l : Fin N) :
    ‖wb_sp ζ ε (charge N) γ g u i l‖ ≤ 4 * M * (charge N / ε * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) := by
  have hc : 0 ≤ charge N := wb_charge_nonneg N
  have hop := ContinuousLinearMap.le_opNorm (Work.Ag g u (γ u i).1 (γ u i).2 - Work.Ag g u (γ u l).1 (γ u i).2)
    (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))
  have hd2 := hLip u hu (γ u i).2 (γ u i).1 (γ u l).1
  have h1 : ‖wb_sp ζ ε (charge N) γ g u i l‖ ≤
      M * ‖(γ u i).1 - (γ u l).1‖ * ‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ := by
    calc ‖wb_sp ζ ε (charge N) γ g u i l‖
        = ‖(Work.Ag g u (γ u i).1 (γ u i).2 - Work.Ag g u (γ u l).1 (γ u i).2)
            (charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1))‖ := rfl
      _ ≤ _ := hop
      _ ≤ (M * ‖(γ u i).1 - (γ u l).1‖) * ‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ :=
          mul_le_mul_of_nonneg_right hd2 (norm_nonneg _)
      _ = M * ‖(γ u i).1 - (γ u l).1‖ * ‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ := by ring
  have h2 := wb_pair_bound hζ hε hc ((γ u i).1 - (γ u l).1)
  calc ‖wb_sp ζ ε (charge N) γ g u i l‖
      ≤ M * ‖(γ u i).1 - (γ u l).1‖ * ‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ := h1
    _ = M * (‖charge N • coreForce ζ ε ((γ u i).1 - (γ u l).1)‖ * ‖(γ u i).1 - (γ u l).1‖) := by ring
    _ ≤ M * (4 * (charge N / ε) * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) :=
        mul_le_mul_of_nonneg_left h2 hM
    _ = 4 * M * (charge N / ε * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) := by ring

theorem wb_split : wb_splitStmt := by
  intro N ζ P Δ C₀ D A entry γ tf Λ M hζ hd hΛ hfb g J hg hM hLip
  have hε : 0 < P.ε := hd.pos.2.1
  have hT0 : 0 ≤ tf := hd.horizon.1
  have hsys := hd.system
  have hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf) := fun i u hu =>
    (hsys.position i (mem_univ i) u hu).continuousWithinAt
  have hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 tf) := fun i u hu =>
    (hsys.velocity i (mem_univ i) u hu).continuousWithinAt
  have hdist : ∀ i l, i ≠ l → ∀ u ∈ Icc 0 tf, (γ u i).1 ≠ (γ u l).1 := fun i l hil u hu =>
    hsys.distinct u hu i (mem_univ i) l (mem_univ l) hil
  have hc : 0 ≤ charge N := wb_charge_nonneg N
  have hs2 : s P N ^ 2 = charge N / P.ε := by
    unfold Work.s
    exact Real.sq_sqrt (div_nonneg hc hε.le)
  have hpt : ∀ u i l, inner ℝ (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
      (wb_grad g u (γ u i) - wb_grad g u (γ u l)) =
      wb_zv ζ P.ε (charge N) γ g u i l + wb_sp ζ P.ε (charge N) γ g u i l := by
    intro u i l
    unfold wb_zv wb_sp
    rw [inner_sub_right, wb_inner_grad, wb_inner_grad]
    ring
  have hZB : ZB ζ P A entry γ tf (wb_grad g) = Work.pairs (Sparse.members A entry) tf
      (fun u i l => wb_zv ζ P.ε (charge N) γ g u i l + wb_sp ζ P.ε (charge N) γ g u i l) := by
    unfold ZB Work.pairs
    simp only [hpt]
  have hZv : Zv ζ P A entry γ tf g = Work.pairs (Sparse.members A entry) tf
      (fun u i l => wb_zv ζ P.ε (charge N) γ g u i l) := rfl
  have hKz : ∀ i l, cp_PC tf (fun u => if i < l then wb_zv ζ P.ε (charge N) γ g u i l else 0) :=
    fun i l => wb_zv_cp hζ hε hg γ hx hv hdist i l
  have hKs : ∀ i l, cp_PC tf (fun u => if i < l then wb_sp ζ P.ε (charge N) γ g u i l else 0) :=
    fun i l => wb_sp_cp hζ hε hg γ hx hv hdist i l
  have hVint := wb_pairs_ii hT0 A entry (K := fun u i l => wb_zv ζ P.ε (charge N) γ g u i l) hKz
  have hPint := wb_pairs_ii hT0 A entry (K := fun u i l => wb_sp ζ P.ε (charge N) γ g u i l) hKs
  obtain ⟨hHint, hpairs⟩ := wb_price hd hΛ hfb
  have hsplitInt : ZB ζ P A entry γ tf (wb_grad g) = Zv ζ P A entry γ tf g +
      ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u,
        ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), wb_sp ζ P.ε (charge N) γ g u i l := by
    rw [hZB, hZv]
    unfold Work.pairs
    simp only [Finset.sum_add_distrib]
    exact intervalIntegral.integral_add hVint hPint
  have hPSbd : ∀ u ∈ Icc 0 tf, ‖∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), wb_sp ζ P.ε (charge N) γ g u i l‖ ≤
      4 * M * ∑ i ∈ Sparse.members A entry u,
        ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
    intro u hu
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [hs2]
    exact wb_sp_bound hζ hε hM hLip u hu i l
  have hPSnorm := intervalIntegral.norm_integral_le_of_norm_le hT0
    (ae_of_all _ fun u hu => hPSbd u (Ioc_subset_Icc_self hu)) (hHint.const_mul (4 * M))
  have hbound : |∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), wb_sp ζ P.ε (charge N) γ g u i l| ≤
      4 * M * (Λ * P.k ^ 2 * s P N ^ 2 * tf) := by
    rw [← Real.norm_eq_abs]
    calc _ ≤ _ := hPSnorm
      _ = 4 * M * Work.pairs (Sparse.members A entry) tf (fun u i l =>
            s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) := by
          rw [intervalIntegral.integral_const_mul]
          rfl
      _ ≤ 4 * M * (Λ * P.k ^ 2 * s P N ^ 2 * tf) := mul_le_mul_of_nonneg_left hpairs (by linarith)
  rw [hsplitInt]
  calc |Zv ζ P A entry γ tf g + ∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u,
        ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), wb_sp ζ P.ε (charge N) γ g u i l|
      ≤ |Zv ζ P A entry γ tf g| + |∫ u in (0 : ℝ)..tf, ∑ i ∈ Sparse.members A entry u,
        ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l), wb_sp ζ P.ε (charge N) γ g u i l| :=
        abs_add_le _ _
    _ ≤ |Zv ζ P A entry γ tf g| + 4 * M * (Λ * P.k ^ 2 * s P N ^ 2 * tf) := by linarith [hbound]
    _ = |Zv ζ P A entry γ tf g| + 4 * M * Λ * P.k ^ 2 * s P N ^ 2 * tf := by ring

end ChaosF.Proofs
