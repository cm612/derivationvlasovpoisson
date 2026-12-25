module

public import ChaosF.Final.Proofs.AdjDefs
public import RepulsiveChaos.Final.Example.FlowJet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # ADJ, J3: the time integral along the flow `(t,z) ↦ ∫_t^τ g_u(X_{u,t} z) du` is a jet on the window. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit intervalIntegral
open scoped ContDiff

/-- Composition of a family of jets (parameter `k i`) with a family of maps (order `β = 0`). -/
theorem adj_int_comp {κ ι V V' : Type} [TopologicalSpace κ] [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (m : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : κ → V → W},
      JetH unitW 0 m W g → (∃ C : ℝ, ∀ a y, ‖g a y‖ ≤ C) → ∀ {k : ι → κ}, Continuous k →
      ∀ {φ : ι → V' → V}, Continuous (fun p : ι × V' => φ p.1 p.2) → (1 ≤ m → JetH unitW 0 m V φ) →
      JetH unitW 0 m W (fun i y => g (k i) (φ i y)) := by
  induction m with
  | zero =>
    intro W _ _ g hg ⟨C, hC⟩ k hk φ hφc _
    rw [JetH] at hg ⊢
    refine ⟨hg.1.comp ((hk.comp continuous_fst).prodMk hφc), ⟨C, fun i y => by simpa [unitW] using hC _ _⟩,
      2 * C, fun i y y' _ => ?_⟩
    simp only [unitW, mul_one, Real.rpow_zero]
    exact (norm_sub_le _ _).trans (by linarith [hC (k i) (φ i y), hC (k i) (φ i y')])
  | succ m ih =>
    intro W _ _ g hg ⟨C, hC⟩ k hk φ hφc hφ
    have hφ' := hφ (by omega)
    rw [JetH] at hg hφ' ⊢
    obtain ⟨hgc, hgd, ⟨K, hK⟩, hgj⟩ := hg
    obtain ⟨_, hφd, ⟨L, hL⟩, hφj⟩ := hφ'
    simp only [unitW, mul_one] at hK hL
    have hfd : ∀ i y, fderiv ℝ (fun y => g (k i) (φ i y)) y =
        (ContinuousLinearMap.compL ℝ V' V W) (fderiv ℝ (g (k i)) (φ i y)) (fderiv ℝ (φ i) y) :=
      fun i y => (((hgd (k i)) (φ i y)).hasFDerivAt.comp y ((hφd i) y).hasFDerivAt).fderiv
    have hφm : 1 ≤ m → JetH unitW 0 m V φ := by
      intro hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact flow_jet_drop_positive flow_jet_ops le_rfl zero_le_one n (hφ (by omega))
    have hA := ih (W := V →L[ℝ] W) hgj ⟨K, hK⟩ hk hφc hφm
    have hB : ∃ K' : ℝ, ∀ i y, ‖fderiv ℝ (g (k i)) (φ i y)‖ ≤ K' * unitW y :=
      ⟨K, fun i y => by simpa [unitW] using hK _ _⟩
    have hB' : ∃ K' : ℝ, ∀ i y, ‖fderiv ℝ (φ i) y‖ ≤ K' * unitW y :=
      ⟨L, fun i y => by simpa [unitW] using hL i y⟩
    have hP := jet_prod (jet_unit_slow V') (jet_unit_slow V') le_rfl zero_le_one m
      (ContinuousLinearMap.compL ℝ V' V W) hB hB' hA hφj
    have hw : (fun y : V' => unitW y * unitW y) = unitW := by
      funext y
      simp [unitW]
    rw [hw] at hP
    refine ⟨hgc.comp ((hk.comp continuous_fst).prodMk hφc),
      fun i => (hgd (k i)).comp (hφd i), ⟨K * L, fun i y => ?_⟩, ?_⟩
    · rw [hfd]
      simp only [unitW, mul_one]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul (hK _ _) (hL i y) (norm_nonneg _) ((norm_nonneg _).trans (hK (k i) (φ i y)))
    · have he : (fun i y => fderiv ℝ (fun y => g (k i) (φ i y)) y) = (fun i y =>
          (ContinuousLinearMap.compL ℝ V' V W) (fderiv ℝ (g (k i)) (φ i y)) (fderiv ℝ (φ i) y)) := by
        funext i y
        exact hfd i y
      rw [he]
      exact hP

/-- A bounded continuous scalar function of the index times a jet (order `β = 0`). -/
theorem adj_int_smul {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ι → ℝ} (hc : Continuous c) {A : ℝ} (hA : ∀ i, |c i| ≤ A) (m : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ι → V → W},
      JetH unitW 0 m W g → JetH unitW 0 m W (fun i y => c i • g i y) := by
  have hbd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ι → V → W) (K : ℝ),
      (∀ i y, ‖g i y‖ ≤ K) → ∀ i y, ‖c i • g i y‖ ≤ A * K := by
    intro W _ _ g K hK i y
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hA i) (hK i y) (norm_nonneg _) ((abs_nonneg _).trans (hA i))
  induction m with
  | zero =>
    intro W _ _ g hg
    rw [JetH] at hg ⊢
    obtain ⟨hgc, ⟨K, hK⟩, _⟩ := hg
    simp only [unitW, mul_one] at hK
    have h := hbd g K hK
    refine ⟨(hc.comp continuous_fst).smul hgc, ⟨A * K, fun i y => by simpa [unitW] using h i y⟩,
      2 * (A * K), fun i y y' _ => ?_⟩
    simp only [unitW, mul_one, Real.rpow_zero]
    exact (norm_sub_le _ _).trans (by linarith [h i y, h i y'])
  | succ m ih =>
    intro W _ _ g hg
    rw [JetH] at hg ⊢
    obtain ⟨hgc, hgd, ⟨K, hK⟩, hgj⟩ := hg
    simp only [unitW, mul_one] at hK
    have hfd : ∀ i y, fderiv ℝ (fun y => c i • g i y) y = c i • fderiv ℝ (g i) y :=
      fun i y => fderiv_fun_const_smul ((hgd i) y) (c i)
    refine ⟨(hc.comp continuous_fst).smul hgc, fun i => (hgd i).const_smul (c i),
      ⟨A * K, fun i y => ?_⟩, ?_⟩
    · rw [hfd]
      simpa [unitW] using hbd (fun i y => fderiv ℝ (g i) y) K hK i y
    · have he : (fun i y => fderiv ℝ (fun y => c i • g i y) y) = (fun i y => c i • fderiv ℝ (g i) y) := by
        funext i y
        exact hfd i y
      rw [he]
      exact ih hgj

/-- The point `s` clamped to `[0,1]`. -/
noncomputable def adj_int_cl (s : ℝ) : ↥(Icc (0 : ℝ) 1) := projIcc 0 1 zero_le_one s

theorem adj_int_cl_continuous : Continuous adj_int_cl := continuous_projIcc (h := zero_le_one)

/-- A jet over `ι × [0,1]` integrates over `[0,1]` to a jet over `ι`, and the derivatives of the integral are
bounded by the integrals of the bounds of the derivatives. -/
theorem adj_int_integral {ι V : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (m : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {h : ι × ↥(Icc (0 : ℝ) 1) → V → W}, JetH unitW 0 m W h →
      JetH unitW 0 m W (fun t y => ∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y) ∧
      ∀ (t : ι) (y : V) (b : ℝ → ℝ), IntervalIntegrable b volume 0 1 → ∀ j ≤ m,
        (∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (h (t, adj_int_cl s)) y‖ ≤ b s) →
        ‖iteratedFDeriv ℝ j (fun y => ∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y) y‖ ≤ ∫ s in (0 : ℝ)..1, b s := by
  have hcont : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ι × ↥(Icc (0 : ℝ) 1) → V → W),
      Continuous (fun p : (ι × ↥(Icc (0 : ℝ) 1)) × V => h p.1 p.2) →
      Continuous (fun p : ι × V => ∫ s in (0 : ℝ)..1, h (p.1, adj_int_cl s) p.2) := by
    intro W _ _ h hc
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ι × V) s => h (p.1, adj_int_cl s) p.2) ?_ 0 1
    exact hc.comp (((continuous_fst.comp continuous_fst).prodMk
      (adj_int_cl_continuous.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  have hsec : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ι × ↥(Icc (0 : ℝ) 1) → V → W),
      Continuous (fun p : (ι × ↥(Icc (0 : ℝ) 1)) × V => h p.1 p.2) → ∀ (t : ι) (y : V),
      Continuous (fun s : ℝ => h (t, adj_int_cl s) y) := by
    intro W _ _ h hc t y
    exact hc.comp ((continuous_const.prodMk adj_int_cl_continuous).prodMk continuous_const)
  have hnorm : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℝ → W) (b : ℝ → ℝ),
      IntervalIntegrable b volume 0 1 → (∀ s ∈ Icc (0 : ℝ) 1, ‖F s‖ ≤ b s) →
      ‖∫ s in (0 : ℝ)..1, F s‖ ≤ ∫ s in (0 : ℝ)..1, b s := by
    intro W _ _ F b hb h
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun s hs => h s (Ioc_subset_Icc_self hs)) hb
  induction m with
  | zero =>
    intro W _ _ _ h hh
    rw [JetH] at hh ⊢
    obtain ⟨hc, ⟨K, hK⟩, _⟩ := hh
    simp only [unitW, mul_one] at hK
    have hb : ∀ t y, ‖∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y‖ ≤ K := by
      intro t y
      refine (hnorm _ (fun _ => K) intervalIntegrable_const (fun s _ => hK _ _)).trans_eq ?_
      simp
    refine ⟨⟨hcont h hc, ⟨K, fun t y => by simpa [unitW] using hb t y⟩, 2 * K, fun t y y' _ => ?_⟩, ?_⟩
    · simp only [unitW, mul_one, Real.rpow_zero]
      exact (norm_sub_le _ _).trans (by linarith [hb t y, hb t y'])
    · intro t y b hbi j hj hbd
      obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact hnorm _ b hbi fun s hs => by simpa only [norm_iteratedFDeriv_zero] using hbd s hs
  | succ m ih =>
    intro W _ _ _ h hh
    rw [JetH] at hh
    obtain ⟨hc, hd, ⟨K, hK⟩, hj⟩ := hh
    simp only [unitW, mul_one] at hK
    obtain ⟨hIH, hIHb⟩ := ih (W := V →L[ℝ] W) hj
    have hDc : Continuous (fun p : (ι × ↥(Icc (0 : ℝ) 1)) × V => fderiv ℝ (h p.1) p.2) := by
      cases m with
      | zero =>
        rw [JetH] at hj
        exact hj.1
      | succ n =>
        rw [JetH] at hj
        exact hj.1
    have hder : ∀ t y, HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y)
        (∫ s in (0 : ℝ)..1, fderiv ℝ (h (t, adj_int_cl s)) y) y := by
      intro t y
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (F := fun y s => h (t, adj_int_cl s) y) (F' := fun y s => fderiv ℝ (h (t, adj_int_cl s)) y)
        (bound := fun _ => K) (s := univ) univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun x => (hsec h hc t x).aestronglyMeasurable
      · exact (hsec h hc t y).intervalIntegrable _ _
      · exact (hsec (fun a y => fderiv ℝ (h a) y) hDc t y).aestronglyMeasurable
      · exact ae_of_all _ fun s _ x _ => hK _ _
      · exact ae_of_all _ fun s _ x _ => ((hd _) x).hasFDerivAt
    have hfd : (fun t y => fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y) y) =
        fun t y => ∫ s in (0 : ℝ)..1, fderiv ℝ (h (t, adj_int_cl s)) y := by
      funext t y
      exact (hder t y).fderiv
    have hb : ∀ t y, ‖∫ s in (0 : ℝ)..1, fderiv ℝ (h (t, adj_int_cl s)) y‖ ≤ K := by
      intro t y
      refine (hnorm _ (fun _ => K) intervalIntegrable_const (fun s _ => hK _ _)).trans_eq ?_
      simp
    refine ⟨?_, ?_⟩
    · rw [JetH]
      refine ⟨hcont h hc, fun t y => (hder t y).differentiableAt, ⟨K, fun t y => ?_⟩, ?_⟩
      · rw [(hder t y).fderiv]
        simpa [unitW] using hb t y
      · rw [hfd]
        exact hIH
    · intro t y b hbi j hjm hbd
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact hnorm _ b hbi fun s hs => by simpa only [norm_iteratedFDeriv_zero] using hbd s hs
      | succ n =>
        rw [← norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, h (t, adj_int_cl s) y) =
            fun y => ∫ s in (0 : ℝ)..1, fderiv ℝ (h (t, adj_int_cl s)) y from congrFun hfd t]
        refine hIHb t y b hbi n (by omega) fun s hs => ?_
        rw [norm_iteratedFDeriv_fderiv]
        exact hbd s hs

/-- **J3**: the time integral along the flow. -/
theorem adj_int {T pad : ℝ} {Φ : ℝ → ℝ → Phase → Phase} (h1 : adj_J1Stmt T pad Φ) : adj_J3Stmt T pad Φ := by
  -- the flow bounds
  obtain ⟨_, ⟨K, hK⟩, _, _⟩ := jet_to_contDiff 4 h1
  set D : ℝ := max 1 K with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨24 * D ^ 4, fun g m hm hm0 hg hgm τ hτ => ?_⟩
  set X : ↥(adj_I T pad) × ↥(adj_I T pad) → Phase → Pos := fun p z => (Φ p.1 p.2 z).1 with hX
  have hXj : JetH unitW 0 4 Pos X := jet_postcomp 4 (ContinuousLinearMap.fst ℝ Pos Pos) h1
  have hXc : Continuous (fun p : (↥(adj_I T pad) × ↥(adj_I T pad)) × Phase => X p.1 p.2) := by
    have h := hXj
    rw [JetH] at h
    exact h.1
  -- the point `u = t + s (τ - t)`
  have hmem : ∀ (t : ↥(adj_I T pad)) (s : ↥(Icc (0 : ℝ) 1)),
      (t : ℝ) + (s : ℝ) * (τ - t) ∈ adj_I T pad := by
    intro t s
    have hc : Convex ℝ (adj_I T pad) := convex_Icc _ _
    simpa [smul_eq_mul] using hc.add_smul_sub_mem t.2 hτ s.2
  let U : ↥(adj_I T pad) × ↥(Icc (0 : ℝ) 1) → ↥(adj_I T pad) := fun p =>
    ⟨(p.1 : ℝ) + (p.2 : ℝ) * (τ - p.1), hmem p.1 p.2⟩
  have hU : Continuous U := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp continuous_fst).add
      ((continuous_subtypeVal.comp continuous_snd).mul
        (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)))
  let Q : ↥(adj_I T pad) × ↥(Icc (0 : ℝ) 1) → ↥(adj_I T pad) × ↥(adj_I T pad) := fun p => (U p, p.1)
  have hQ : Continuous Q := hU.prodMk continuous_fst
  -- the integrand
  have hgb : ∃ C : ℝ, ∀ (u : ↥(adj_I T pad)) (x : Pos), ‖g u x‖ ≤ C := by
    have h := hg
    rw [JetH] at h
    obtain ⟨C, hC⟩ := h.2.2.1 |> fun _ => (show ∃ C : ℝ, ∀ u ∈ adj_I T pad, m u ≤ C from by
      obtain ⟨C, hC⟩ := (isCompact_Icc.bddAbove_image hm : BddAbove (m '' adj_I T pad))
      exact ⟨C, fun u hu => hC ⟨u, hu, rfl⟩⟩)
    refine ⟨C, fun u x => ?_⟩
    have := hgm u u.2 0 (by omega) x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (hC u u.2)
  have hcomp : JetH unitW 0 4 ℝ (fun p z => g (U p : ℝ) (X (Q p) z)) :=
    adj_int_comp (V' := Phase) 4 hg hgb (k := U) hU (φ := fun p z => X (Q p) z)
      (hXc.comp ((hQ.comp continuous_fst).prodMk continuous_snd))
      (fun _ => jet_reindex 4 hXj hQ)
  have hτt : ∀ t : ↥(adj_I T pad), |τ - (t : ℝ)| ≤ (T + pad / 2) - (-(pad / 2)) := by
    intro t
    have h1 : τ ∈ Icc (-(pad / 2)) (T + pad / 2) := hτ
    have h2 : (t : ℝ) ∈ Icc (-(pad / 2)) (T + pad / 2) := t.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hfull : JetH unitW 0 4 ℝ (fun (p : ↥(adj_I T pad) × ↥(Icc (0 : ℝ) 1)) z =>
      (τ - (p.1 : ℝ)) • g (U p : ℝ) (X (Q p) z)) :=
    adj_int_smul (c := fun p : ↥(adj_I T pad) × ↥(Icc (0 : ℝ) 1) => τ - (p.1 : ℝ))
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
      (fun p => hτt p.1) 4 hcomp
  obtain ⟨hI, hIb⟩ := adj_int_integral (ι := ↥(adj_I T pad)) (V := Phase) 4 hfull
  -- substitution
  have hsub : ∀ (t : ↥(adj_I T pad)) (F : ℝ → ℝ),
      (∫ s in (0 : ℝ)..1, (τ - (t : ℝ)) • F ((t : ℝ) + (adj_int_cl s : ℝ) * (τ - t))) =
        ∫ u in (t : ℝ)..τ, F u := by
    intro t F
    have h : (∫ s in (0 : ℝ)..1, (τ - (t : ℝ)) • F ((t : ℝ) + (adj_int_cl s : ℝ) * (τ - t))) =
        ∫ s in (0 : ℝ)..1, (τ - (t : ℝ)) • F ((t : ℝ) + (τ - t) * s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      simp only [adj_int_cl, projIcc_of_mem zero_le_one hs, mul_comm s]
    rw [h, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_add_mul]
    simp
  have hfun : (fun (t : ↥(adj_I T pad)) (z : Phase) => ∫ u in (t : ℝ)..τ, g u (Φ u t z).1) =
      fun (t : ↥(adj_I T pad)) (z : Phase) => ∫ s in (0 : ℝ)..1, (τ - (t : ℝ)) • g (U (t, adj_int_cl s) : ℝ) (X (Q (t, adj_int_cl s)) z) := by
    funext t z
    exact (hsub t (fun u => g u (Φ u t z).1)).symm
  refine ⟨hfun ▸ hI, fun t ht z j hj => ?_⟩
  set t' : ↥(adj_I T pad) := ⟨t, ht⟩ with ht'
  have hft : (fun z : Phase => ∫ u in t..τ, g u (Φ u t z).1) =
      fun z => ∫ s in (0 : ℝ)..1,
        (τ - (t' : ℝ)) • g (U (t', adj_int_cl s) : ℝ) (X (Q (t', adj_int_cl s)) z) :=
    congrFun hfun t'
  rw [hft]
  let b : ℝ → ℝ := fun s => |τ - t| * (24 * D ^ 4 * m (U (t', adj_int_cl s)))
  have hbc : Continuous b := by
    have hmc : Continuous (fun u : ↥(adj_I T pad) => m u) := hm.comp_continuous continuous_subtypeVal fun u => u.2
    exact continuous_const.mul (continuous_const.mul
      (hmc.comp (hU.comp (continuous_const.prodMk adj_int_cl_continuous))))
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (fun z : Phase =>
      (τ - (t' : ℝ)) • g (U (t', adj_int_cl s) : ℝ) (X (Q (t', adj_int_cl s)) z)) z‖ ≤ b s := by
    intro s _
    set p := (t', adj_int_cl s) with hp
    have hgc : ContDiff ℝ 4 (g (U p)) := (jet_to_contDiff 4 hg).1 (U p)
    have hXd : ContDiff ℝ 4 (X (Q p)) := (jet_to_contDiff 4 hXj).1 (Q p)
    have hXD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (X (Q p)) z‖ ≤ D ^ i := by
      intro i hi hij
      have h4 : i ≤ 4 := by omega
      have hΦd : ContDiff ℝ 4 (fun z => Φ (Q p).1 (Q p).2 z) := (jet_to_contDiff 4 h1).1 (Q p)
      have hK' := hK (Q p) z i hi h4
      simp only [unitW, mul_one] at hK'
      have hXe : X (Q p) = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (fun z => Φ (Q p).1 (Q p).2 z) := rfl
      rw [hXe]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left (ContinuousLinearMap.fst ℝ Pos Pos)
        hΦd.contDiffAt (n := i) (by exact_mod_cast h4)).trans ?_
      have h5 : K ≤ D ^ i := (le_max_right 1 K).trans (le_self_pow₀ hD1 (by omega))
      calc ‖ContinuousLinearMap.fst ℝ Pos Pos‖ * ‖iteratedFDeriv ℝ i (fun z => Φ (Q p).1 (Q p).2 z) z‖
          ≤ 1 * D ^ i := mul_le_mul (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := Pos) (F := Pos)) (hK'.trans h5)
            (norm_nonneg _) zero_le_one
        _ = D ^ i := one_mul _
    have hc := norm_iteratedFDeriv_comp_le hgc hXd (n := j) (by exact_mod_cast hj) z
      (C := m (U p)) (D := D) (fun i hi => hgm _ (U p).2 i (by omega) _) hXD
    have hcd : ContDiff ℝ 4 (fun z => g (U p) (X (Q p) z)) := hgc.comp hXd
    rw [iteratedFDeriv_const_smul_apply' (a := τ - (t' : ℝ))
      (hcd.of_le (by exact_mod_cast hj)).contDiffAt, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hc.trans ?_) (abs_nonneg _)
    have hmu : 0 ≤ m (U p) := hm0 _ (U p).2
    have hfac : (j.factorial : ℝ) ≤ 24 := by
      have : j.factorial ≤ 24 := (Nat.factorial_le hj).trans (by decide)
      exact_mod_cast this
    have hDj : D ^ j ≤ D ^ 4 := pow_le_pow_right₀ hD1 hj
    calc (j.factorial : ℝ) * m (U p) * D ^ j ≤ 24 * m (U p) * D ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hmu) hDj (by positivity) (by positivity)
      _ = 24 * D ^ 4 * m (U p) := by ring
  refine (hIb t' z b (hbc.intervalIntegrable _ _) j hj hbound).trans ?_
  have hint : (∫ s in (0 : ℝ)..1, (τ - t) * m (U (t', adj_int_cl s))) = ∫ u in t..τ, m u :=
    hsub t' m
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, m (U (t', adj_int_cl s)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => hm0 _ (U (t', adj_int_cl s)).2
  have hb : (∫ s in (0 : ℝ)..1, b s) = 24 * D ^ 4 * |(∫ u in t..τ, m u)| := by
    rw [← hint]
    simp only [b, intervalIntegral.integral_const_mul]
    rw [abs_mul, abs_of_nonneg hnn]
    ring
  exact hb.le

end ChaosF.Proofs
