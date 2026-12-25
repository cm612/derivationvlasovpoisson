module

public import ChaosF.Section3.Proofs.WkProfile
public import RepulsiveChaos.Long.Endgame

/-! # Part F, work estimates: the rescaling of `Work.Data` to the data of Part D (prefix `wk_`)

Units: length `ε`, speed `U`, time `ε/U`.  The interaction strength is `λ = s²/U²`.  The paths are frozen outside `[0, tf]` (clamped time). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset
open Classical

variable {N : ℕ}

/-- Time clamped to `[0,tf]`. -/
noncomputable def wk_cl (tf u : ℝ) : ℝ := max 0 (min u tf)

theorem wk_cl_mem {tf : ℝ} (h : 0 ≤ tf) (u : ℝ) : wk_cl tf u ∈ Icc 0 tf :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem wk_cl_eq {tf u : ℝ} (h : u ∈ Icc 0 tf) : wk_cl tf u = u := by
  unfold wk_cl; rw [min_eq_left h.2, max_eq_right h.1]

theorem wk_cl_continuous (tf : ℝ) : Continuous (wk_cl tf) := by
  unfold wk_cl; exact continuous_const.max (continuous_id.min continuous_const)

/-- The increasing enumeration of the labels of `A`. -/
noncomputable def wk_emb (A : Finset (Fin N)) : Fin A.card ↪ Fin N := (A.orderEmbOfFin rfl).toEmbedding

theorem wk_emb_lt (A : Finset (Fin N)) {i j : Fin A.card} : wk_emb A i < wk_emb A j ↔ i < j :=
  (A.orderEmbOfFin rfl).lt_iff_lt

theorem wk_emb_mem (A : Finset (Fin N)) (i : Fin A.card) : wk_emb A i ∈ A := A.orderEmbOfFin_mem rfl i

theorem wk_map_univ (A : Finset (Fin N)) : (univ : Finset (Fin A.card)).map (wk_emb A) = A := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by simp)
  obtain ⟨i, -, rfl⟩ := mem_map.1 hx
  exact wk_emb_mem A i

theorem wk_range (A : Finset (Fin N)) : range (wk_emb A) = (A : Set (Fin N)) := by
  ext x
  have h := congrArg (fun s : Finset (Fin N) => x ∈ s) (wk_map_univ A)
  simpa using h

theorem wk_sum_emb {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) (F : Fin N → M) :
    ∑ i : Fin A.card, F (wk_emb A i) = ∑ i ∈ A, F i := by
  conv_rhs => rw [← wk_map_univ A]
  rw [sum_map]

theorem wk_sum_emb_ne {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) (i : Fin A.card) (F : Fin N → M) :
    ∑ j ∈ univ.filter (fun j => i ≠ j), F (wk_emb A j) = ∑ l ∈ A.erase (wk_emb A i), F l := by
  have h : (univ.filter (fun j => i ≠ j)).map (wk_emb A) = A.erase (wk_emb A i) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨fun h => hj ((wk_emb A).injective h).symm, wk_emb_mem A j⟩
    · rintro ⟨hx, hxA⟩
      rw [← wk_map_univ A] at hxA
      obtain ⟨j, -, rfl⟩ := mem_map.1 hxA
      exact ⟨j, fun h => hx (by rw [h]), rfl⟩
  rw [← h, sum_map]

theorem wk_sum_emb_Ioi {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) (i : Fin A.card) (F : Fin N → M) :
    ∑ j ∈ Finset.Ioi i, F (wk_emb A j) = ∑ l ∈ A.filter (fun l => wk_emb A i < l), F l := by
  have h : (Finset.Ioi i).map (wk_emb A) = A.filter (fun l => wk_emb A i < l) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Ioi, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨wk_emb_mem A j, (wk_emb_lt A).2 hj⟩
    · rintro ⟨hxA, hx⟩
      rw [← wk_map_univ A] at hxA
      obtain ⟨j, -, rfl⟩ := mem_map.1 hxA
      exact ⟨j, (wk_emb_lt A).1 hx, rfl⟩
  rw [← h, sum_map]

/-- The paths of the labels `e` in the units, with exterior acceleration `F` (physical). -/
noncomputable def wk_paths (P : Pars) (γ : ℝ → Config N) (tf : ℝ) {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) : StressPaths n where
  x τ i := P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (e i)).1
  v τ i := P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (e i)).2
  f τ i := (P.ε / P.U ^ 2) • F (γ (wk_cl tf (τ * (P.ε / P.U)))) (e i)

noncomputable def wk_params (N : ℕ) (P : Pars) (tf : ℝ) (D : ℕ) (delta C₀ : ℝ) : StressParams :=
  ⟨N, ⌊P.k⌋₊, tf * (P.U / P.ε), 2 * (D : ℝ) + 3, delta, sigmaStar, charge N / P.ε / P.U ^ 2, 2 * C₀⟩

noncomputable def wk_apaths (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf : ℝ) : StressPaths A.card :=
  wk_paths P γ tf (wk_emb A) (acc ζ P.ε A)

noncomputable def wk_fpaths (P : Pars) (γ : ℝ → Config N) (tf : ℝ) : StressPaths N :=
  wk_paths P γ tf id (fun _ _ => 0)

noncomputable def wk_full (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf : ℝ) (D : ℕ) (delta C₀ : ℝ) :
    FullStress (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) :=
  ⟨wk_fpaths P γ tf, wk_emb A⟩

section Basic

variable {P : Pars} {tf : ℝ}

theorem wk_time_mem (hU : 0 < P.U) (hε : 0 < P.ε) {τ : ℝ} (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) :
    τ * (P.ε / P.U) ∈ Icc 0 tf := by
  have hc : 0 < P.ε / P.U := div_pos hε hU
  refine ⟨mul_nonneg hτ.1 hc.le, ?_⟩
  have := mul_le_mul_of_nonneg_right hτ.2 hc.le
  refine this.trans_eq ?_
  field_simp

/-- Change of variables to physical time. -/
theorem wk_integral_time (hU : 0 < P.U) (hε : 0 < P.ε) (F : ℝ → ℝ) (t₁ t₂ : ℝ) :
    ∫ τ in t₁..t₂, F (τ * (P.ε / P.U)) = (P.U / P.ε) * ∫ u in (t₁ * (P.ε / P.U))..(t₂ * (P.ε / P.U)), F u := by
  have hc : P.ε / P.U ≠ 0 := (div_pos hε hU).ne'
  rw [intervalIntegral.integral_comp_mul_right F hc, smul_eq_mul, inv_div]

end Basic

section Main

variable [ProfileFamily] {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf delta : ℝ}

/-- The dimensionless pair force vector is the physical one. -/
theorem wk_pair_force (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hU : 0 < P.U) (hε : 0 < P.ε)
    {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) (τ : ℝ) (i j : Fin n)
    (hne : (γ (wk_cl tf (τ * (P.ε / P.U))) (e i)).1 ≠ (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1) :
    dimForce (wk_params N P tf D delta C₀) (relR (wk_paths P γ tf e F) τ i j) • relN (wk_paths P γ tf e F) τ i j =
      (P.ε / P.U ^ 2) • (charge N • coreForce ζ P.ε
        ((γ (wk_cl tf (τ * (P.ε / P.U))) (e i)).1 - (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1)) := by
  set X := (γ (wk_cl tf (τ * (P.ε / P.U))) (e i)).1 - (γ (wk_cl tf (τ * (P.ε / P.U))) (e j)).1 with hX
  have hX0 : X ≠ 0 := sub_ne_zero.2 hne
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX0
  have hrx : relX (wk_paths P γ tf e F) τ i j = P.ε⁻¹ • X := by
    simp only [relX, wk_paths, hX, smul_sub]
  have hr : relR (wk_paths P γ tf e F) τ i j = ‖X‖ / P.ε := by
    rw [relR, hrx, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, div_eq_inv_mul]
  have hN : relN (wk_paths P γ tf e F) τ i j = ‖X‖⁻¹ • X := by
    rw [relN, hr, hrx, smul_smul]
    congr 1
    field_simp
  have hdf : dimForce (wk_params N P tf D delta C₀) (‖X‖ / P.ε) =
      charge N / P.ε / P.U ^ 2 * cutG ζ sigmaStar (‖X‖ / P.ε) := by
    unfold dimForce wk_params
    dsimp only
    rw [hg]
  rw [hr, hN, wk_coreForce_of_ne hX0, hdf]
  simp only [smul_smul]
  congr 1
  rw [Real.rpow_neg hε.le, Real.rpow_two]
  field_simp

/-- Continuity of the physical pair force along the paths. -/
theorem wk_force_cont (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (i l : Fin N) (hil : i ≠ l) :
    ContinuousOn (fun u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (Icc 0 tf) := by
  intro u hu
  have hi : ContinuousWithinAt (fun u => (γ u i).1) (Icc 0 tf) u :=
    (hd.system.position i (mem_univ _) u hu).continuousWithinAt
  have hl : ContinuousWithinAt (fun u => (γ u l).1) (Icc 0 tf) u :=
    (hd.system.position l (mem_univ _) u hu).continuousWithinAt
  have hne : (γ u i).1 - (γ u l).1 ≠ 0 :=
    sub_ne_zero.2 (hd.system.distinct u hu i (mem_univ _) l (mem_univ _) hil)
  exact (wk_coreForce_continuousAt hζ hd.pos.2.1 hne).comp_continuousWithinAt (f := fun u => (γ u i).1 - (γ u l).1) (hi.sub hl)

theorem wk_acc_cont (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (S : Finset (Fin N)) (i : Fin N) :
    ContinuousOn (fun u => acc ζ P.ε S (γ u) i) (Icc 0 tf) := by
  have h : ContinuousOn (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ S ∧ l ≠ i), coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (Icc 0 tf) :=
    continuousOn_finsetSum _ (fun l hl => wk_force_cont hζ hd i l (Finset.mem_filter.1 hl).2.2.symm)
  exact h.const_smul (charge N)

/-- Positions and velocities in the units: continuity and derivatives. -/
theorem wk_cont_cl (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {E : Type*} [TopologicalSpace E] {G : ℝ → E}
    (hG : ContinuousOn G (Icc 0 tf)) : Continuous (fun τ => G (wk_cl tf (τ * (P.ε / P.U)))) :=
  hG.comp_continuous ((wk_cl_continuous tf).comp (continuous_id.mul continuous_const))
    (fun _ => wk_cl_mem hd.horizon.1 _)

theorem wk_path_cont (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) (i : Fin n) :
    Continuous (fun τ => (wk_paths P γ tf e F).x τ i) ∧ Continuous (fun τ => (wk_paths P γ tf e F).v τ i) := by
  have hx : ContinuousOn (fun u => (γ u (e i)).1) (Icc 0 tf) := fun u hu =>
    (hd.system.position (e i) (mem_univ _) u hu).continuousWithinAt
  have hv : ContinuousOn (fun u => (γ u (e i)).2) (Icc 0 tf) := fun u hu =>
    (hd.system.velocity (e i) (mem_univ _) u hu).continuousWithinAt
  exact ⟨(wk_cont_cl hd hx).const_smul P.ε⁻¹, (wk_cont_cl hd hv).const_smul P.U⁻¹⟩

theorem wk_pos_deriv (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) (i : Fin n)
    {τ : ℝ} (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) :
    HasDerivWithinAt (fun σ => (wk_paths P γ tf e F).x σ i) ((wk_paths P γ tf e F).v τ i) (Icc 0 (tf * (P.U / P.ε))) τ := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hm := wk_time_mem hU hε hτ
  have h := hd.system.position (e i) (mem_univ _) _ hm
  have hc : HasDerivWithinAt (fun σ : ℝ => σ * (P.ε / P.U)) (P.ε / P.U) (Icc 0 (tf * (P.U / P.ε))) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (P.ε / P.U)).hasDerivWithinAt
  have hcomp := (h.scomp τ hc (fun σ hσ => wk_time_mem hU hε hσ)).const_smul P.ε⁻¹
  have e1 : (wk_paths P γ tf e F).v τ i = P.ε⁻¹ • (P.ε / P.U) • (γ (τ * (P.ε / P.U)) (e i)).2 := by
    simp only [wk_paths, wk_cl_eq hm, smul_smul]
    congr 1
    field_simp
  rw [e1]
  refine hcomp.congr (fun σ hσ => ?_) ?_
  · simp only [wk_paths, wk_cl_eq (wk_time_mem hU hε hσ), Function.comp_apply, Pi.smul_apply]
  · simp only [wk_paths, wk_cl_eq hm, Function.comp_apply, Pi.smul_apply]

/-- The velocity in the units satisfies the integral equation as soon as the force is the physical acceleration. -/
theorem wk_vel_int (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) (i : Fin n)
    (G : ℝ → Pos) (hG : ContinuousOn G (Icc 0 tf))
    (hder : ∀ u ∈ Icc 0 tf, HasDerivWithinAt (fun u => (γ u (e i)).2) (G u) (Icc 0 tf) u)
    (a : ℝ → Pos) (ha : ∀ τ ∈ Icc 0 (tf * (P.U / P.ε)), a τ = (P.ε / P.U ^ 2) • G (τ * (P.ε / P.U)))
    {τ : ℝ} (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) :
    (wk_paths P γ tf e F).v τ i = (wk_paths P γ tf e F).v 0 i + ∫ u in Icc 0 τ, a u := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hsub : Icc 0 τ ⊆ Icc 0 (tf * (P.U / P.ε)) := Icc_subset_Icc le_rfl hτ.2
  have hd' : ∀ σ ∈ Ioo 0 τ, HasDerivAt (fun σ => (wk_paths P γ tf e F).v σ i) (a σ) σ := by
    intro σ hσ
    have hσ' : σ ∈ Icc 0 (tf * (P.U / P.ε)) := hsub (Ioo_subset_Icc_self hσ)
    have hm := wk_time_mem hU hε hσ'
    have hm' : σ * (P.ε / P.U) ∈ Ioo 0 tf := by
      have hc : 0 < P.ε / P.U := div_pos hε hU
      refine ⟨mul_pos hσ.1 hc, ?_⟩
      have h2 : σ < tf * (P.U / P.ε) := hσ.2.trans_le hτ.2
      refine (mul_lt_mul_of_pos_right h2 hc).trans_eq ?_
      field_simp
    have h := (hder _ hm).hasDerivAt (Icc_mem_nhds hm'.1 hm'.2)
    have hc : HasDerivAt (fun σ : ℝ => σ * (P.ε / P.U)) (P.ε / P.U) σ := by
      simpa using (hasDerivAt_id σ).mul_const (P.ε / P.U)
    have hcomp := (h.scomp σ hc).const_smul P.U⁻¹
    have e1 : a σ = P.U⁻¹ • (P.ε / P.U) • G (σ * (P.ε / P.U)) := by
      rw [ha σ hσ', smul_smul]
      congr 1
      field_simp
    rw [e1]
    refine hcomp.congr_of_eventuallyEq ?_
    have hn : Ioo 0 τ ∈ nhds σ := isOpen_Ioo.mem_nhds hσ
    filter_upwards [hn] with ρ hρ
    have := wk_time_mem hU hε (hsub (Ioo_subset_Icc_self hρ))
    simp only [wk_paths, wk_cl_eq this, Function.comp_apply, Pi.smul_apply]
  have hac : ContinuousOn a (Icc 0 τ) := by
    have h2 : ContinuousOn (fun σ => G (σ * (P.ε / P.U))) (Icc 0 τ) :=
      hG.comp (f := fun σ => σ * (P.ε / P.U)) (continuous_id.mul continuous_const).continuousOn
        (fun σ hσ => wk_time_mem hU hε (hsub hσ))
    have h1 : ContinuousOn (fun σ => (P.ε / P.U ^ 2) • G (σ * (P.ε / P.U))) (Icc 0 τ) := h2.const_smul (P.ε / P.U ^ 2)
    exact h1.congr (fun σ hσ => ha σ (hsub hσ))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
    ((wk_path_cont hd e F i).2.continuousOn) hd' (hac.intervalIntegrable_of_Icc hτ.1)
  rw [intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc] at hint
  rw [hint]
  abel

/-- The total physical acceleration. -/
noncomputable def wk_total (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (l : Fin N) : Pos :=
  charge N • ∑ j ∈ univ.erase l, coreForce ζ ε ((Z l).1 - (Z j).1)

theorem wk_velocity (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (l : Fin N) :
    ∀ u ∈ Icc 0 tf, HasDerivWithinAt (fun u => (γ u l).2) (wk_total ζ P.ε (γ u) l) (Icc 0 tf) u := by
  intro u hu
  have := hd.system.velocity l (mem_univ _) u hu
  rwa [add_zero] at this

theorem wk_total_cont (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (l : Fin N) :
    ContinuousOn (fun u => wk_total ζ P.ε (γ u) l) (Icc 0 tf) := by
  have h : ContinuousOn (fun u => ∑ j ∈ Finset.univ.erase l, coreForce ζ P.ε ((γ u l).1 - (γ u j).1)) (Icc 0 tf) :=
    continuousOn_finsetSum _ (fun j hj => wk_force_cont hζ hd l j (Finset.mem_erase.1 hj).1.symm)
  exact h.const_smul (charge N)

theorem wk_total_split (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (Z : Config N) {i : Fin N} (hi : i ∈ A) :
    wk_total ζ ε Z i = (∑ l ∈ A.erase i, charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) + acc ζ ε A Z i := by
  unfold wk_total acc
  rw [← smul_sum, ← smul_add]
  congr 1
  have h : univ.erase i = A.erase i ∪ univ.filter (fun l => l ∉ A ∧ l ≠ i) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
    constructor
    · intro hl
      by_cases h : l ∈ A
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr ⟨h, hl⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> exact h
  rw [h, sum_union]
  rw [Finset.disjoint_left]
  intro l hl h'
  exact (mem_filter.1 h').2.1 (mem_erase.1 hl).2

theorem wk_distinct (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (u : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (γ (wk_cl tf u) i).1 ≠ (γ (wk_cl tf u) j).1 :=
  hd.system.distinct _ (wk_cl_mem hd.horizon.1 _) i (mem_univ _) j (mem_univ _) hij

theorem wk_relR_pos (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {n : ℕ} (e : Fin n → Fin N) (F : Config N → Fin N → Pos) (τ : ℝ)
    {i j : Fin n} (hij : e i ≠ e j) : 0 < relR (wk_paths P γ tf e F) τ i j := by
  unfold relR relX
  refine norm_pos_iff.2 (sub_ne_zero.2 (fun h => ?_))
  exact wk_distinct hd (τ * (P.ε / P.U)) hij (smul_right_injective Pos (inv_ne_zero hd.pos.2.1.ne') h)

/-- The dimensionless acceleration of the full configuration. -/
theorem wk_full_accel (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (τ : ℝ) (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) (l : Fin N) :
    dimAccel (wk_params N P tf D delta C₀) (wk_fpaths P γ tf) τ l =
      (P.ε / P.U ^ 2) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) l := by
  have hm := wk_time_mem hd.pos.1 hd.pos.2.1 hτ
  have hf : (wk_fpaths P γ tf).f τ l = 0 := by simp [wk_fpaths, wk_paths]
  have hs : (univ.filter (fun j : Fin N => l ≠ j)) = univ.erase l := by
    ext j; simp [eq_comm]
  unfold dimAccel wk_total
  rw [hf, add_zero]
  change (∑ j ∈ univ.filter (fun j : Fin N => l ≠ j), _) = _
  rw [hs, smul_sum, smul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have h := wk_pair_force (D := D) (delta := delta) (C₀ := C₀) (γ := γ) (tf := tf) hg hd.pos.1 hd.pos.2.1 id (fun _ _ => (0 : Pos)) τ l j
    (wk_distinct hd _ (mem_erase.1 hj).1.symm)
  rw [wk_cl_eq hm] at h
  exact h

/-- The dimensionless acceleration of the labels of `A`, exterior included. -/
theorem wk_A_accel (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar) (hd : Work.Data ζ P Δ C₀ D A entry γ tf)
    (τ : ℝ) (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε))) (i : Fin A.card) :
    dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) τ i =
      (P.ε / P.U ^ 2) • wk_total ζ P.ε (γ (τ * (P.ε / P.U))) (wk_emb A i) := by
  have hm := wk_time_mem hd.pos.1 hd.pos.2.1 hτ
  have hf : (wk_apaths ζ P A γ tf).f τ i = (P.ε / P.U ^ 2) • acc ζ P.ε A (γ (τ * (P.ε / P.U))) (wk_emb A i) := by
    simp [wk_apaths, wk_paths, wk_cl_eq hm]
  unfold dimAccel
  rw [hf, wk_total_split ζ P.ε A _ (wk_emb_mem A i), smul_add, ← wk_sum_emb_ne A i, smul_sum]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  have h := wk_pair_force (D := D) (delta := delta) (C₀ := C₀) (γ := γ) (tf := tf) hg hd.pos.1 hd.pos.2.1 (wk_emb A) (acc ζ P.ε A) τ i j
    (wk_distinct hd _ (fun h => (mem_filter.1 hj).2 ((wk_emb A).injective h)))
  rw [wk_cl_eq hm] at h
  exact h

end Main

end ChaosF.Proofs
