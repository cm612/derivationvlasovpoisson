module

public import ChaosF.Final.Proofs.TrjFarI
public import ChaosF.Final.Proofs.TrjFarN
public import ChaosF.Final.Proofs.TrjFarC
public import ChaosF.Final.Proofs.TrjFarH
public import ChaosF.Final.Proofs.TrjLgA
public import ChaosF.Final.Proofs.TrjLgC
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

/-! # Part F, `trj_far` (prefix `trj_`): the far-force integral, `TrjFarStmt`

Grid `t_l = min T (l N^{-10})` with `mt = 12`. On each grid time the good set is the intersection of
`trf_centred`, `trf_abs` (with `κ = triKap`) and `lga_time`, each at confidence `a+3`. For `u` in
`[t_l, t_l + δ]`, `tri_point` bounds the far force by the centred term, the pair term and the mesh
budget; the integrand is bounded pointwise by `K N^{2/3}`, so the integral is `≤ K T N D`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The cutoff `κ` of `trf_abs` at the scale `c = r_c/2`, `D = N^{-1/3}`. -/
noncomputable def triKap (N : ℕ) (x : ChaosF.Pos) : ℝ :=
  if ‖x‖ ≤ 2 * trfD N then 8 / (max ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ‖x‖) ^ 2 else 0

lemma triKap_meas (N : ℕ) : Measurable (triKap N) := by
  unfold triKap
  refine Measurable.ite (measurableSet_le measurable_norm measurable_const) ?_ measurable_const
  exact measurable_const.div ((measurable_const.max measurable_norm).pow_const 2)

lemma triKap_nonneg (N : ℕ) (x : ChaosF.Pos) : 0 ≤ triKap N x := by
  unfold triKap; split_ifs <;> positivity

lemma triKap_symm (N : ℕ) (x : ChaosF.Pos) : triKap N (-x) = triKap N x := by
  unfold triKap; rw [norm_neg]

lemma triKap_le (N : ℕ) (x : ChaosF.Pos) :
    triKap N x ≤ 8 / max ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ‖x‖ ^ 2 := by
  unfold triKap; split_ifs
  · exact le_refl _
  · positivity

lemma triKap_zero (N : ℕ) (x : ChaosF.Pos) (h : 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) < ‖x‖) :
    triKap N x = 0 := by
  unfold triKap trfD
  rw [if_neg (not_le.2 h)]

lemma tri_choose {X : Type*} {P : ℝ → Set X → Prop} {S : Set ℝ}
    (h : ∀ t ∈ S, ∃ G : Set X, P t G) : ∃ G : ℝ → Set X, ∀ t ∈ S, P t (G t) := by
  choose! G hG using h
  exact ⟨G, hG⟩

lemma tri_sg_weaken {N : ℕ} {μ : Measure (ChaosF.Config N)} {a a' : ℝ}
    {G : Set (ChaosF.Config N)} (h : a ≤ a') (hG : ChaosF.SampleGood a' 1 μ G) :
    ChaosF.SampleGood a 1 μ G := by
  refine ⟨hG.1, hG.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp : 0 ≤ ChaosF.likelihoodScale N := by unfold ChaosF.likelihoodScale; positivity
  rw [one_mul, one_mul]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_right h hp]

lemma tri_sg_three {N : ℕ} (hp : 1 ≤ ChaosF.likelihoodScale N) {a : ℝ}
    {μ : Measure (ChaosF.Config N)} {G1 G2 G3 : Set (ChaosF.Config N)}
    (h1 : ChaosF.SampleGood (a + 3) 1 μ G1) (h2 : ChaosF.SampleGood (a + 3) 1 μ G2)
    (h3 : ChaosF.SampleGood (a + 3) 1 μ G3) : ChaosF.SampleGood a 1 μ (G1 ∩ G2 ∩ G3) := by
  have h12 := central_sample_inter (μ := μ) (a := a + 2) (a' := a + 3) (by linarith) hp h1 h2
  have h3' := tri_sg_weaken (a := a + 2) (a' := a + 3) (by linarith) h3
  have h123 := central_sample_inter (μ := μ) (a := a + 1) (a' := a + 2) (by linarith) hp h12 h3'
  exact tri_sg_weaken (by linarith) h123

lemma tri_W {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add hN0, Real.rpow_one]

/-- The far-force sum at a time `u` in the grid cell of `s₀`, from the three tests at `s₀`. -/
lemma tri_pointwise {N : ℕ} (hN1 : 1 ≤ N) {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (hβ : 7 / 10 ≤ β)
    (hβ1 : β ≤ 1) {Z : ℝ → ChaosF.Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t)
    (K : ChaosF.Pos → ChaosF.Pos)
    (hK : ∀ x : ChaosF.Pos, (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖x‖ → K x = (‖x‖ ^ 3)⁻¹ • x)
    (f : ℝ → ChaosF.Phase → ℝ) {T Cf Ct Cc Ca L₀ C₁ δ : ℝ} (hCf : 0 ≤ Cf) (hCt : 0 ≤ Ct)
    (hL₀ : 0 ≤ L₀) (hC₁ : 0 ≤ C₁) (hCa : 0 ≤ Ca)
    (hEb : ∀ u ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T, ∀ X Y : ChaosF.Pos,
      ‖ChaosF.E f u X - ChaosF.E f s Y‖ ≤ Cf * ‖X - Y‖ + Ct * |u - s|)
    (hLip : ∀ x y : ChaosF.Pos, ‖trfK N x - trfK N y‖ ≤ L₀ * N * ‖x - y‖)
    (hδ : δ = (N : ℝ) ^ (-(10 : ℝ))) (hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1)
    (hrc8 : 8 * (C₁ * ChaosF.likelihoodScale N * δ) ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)))
    {s₀ u : ℝ} (hs : s₀ ≤ u) (hud : u - s₀ ≤ δ) (hs0 : s₀ ∈ Icc (0 : ℝ) T)
    (hu : u ∈ Icc (0 : ℝ) T)
    (hcen : ∑ i : Fin N, ‖∑ j ∈ univ.erase i, ChaosF.charge N • trfK N ((Z s₀ i).1 - (Z s₀ j).1)
      - ChaosF.E f s₀ (Z s₀ i).1‖ ≤ Cc * N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hκ : ∑ i : Fin N, ∑ j ∈ univ.erase i, ChaosF.charge N *
      (if ‖(Z s₀ i).1 - (Z s₀ j).1‖ ≤ 2 * trfD N then
        8 / (max ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ‖(Z s₀ i).1 - (Z s₀ j).1‖) ^ 2 else 0)
      ≤ Ca * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + ChaosF.likelihoodScale N ^ 2 *
          (ChaosF.charge N / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2)))
    (hdisp : ∀ i : Fin N, 1 + ‖(Z s₀ i).2‖ ≤ C₁ * ChaosF.likelihoodScale N) :
    ∑ i : Fin N, ‖∑ j ∈ (univ.erase i).filter
        (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
        ChaosF.charge N • K ((Z u i).1 - (Z u j).1) - ChaosF.E f u (Z u i).1‖ ≤
      (Cc + 5 * Ca + 2 * L₀ * C₁ + Cf * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hp0 : 0 ≤ ChaosF.likelihoodScale N := by unfold ChaosF.likelihoodScale; positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact (Real.rpow_pos_of_pos hNpos _).le
  have hB0 : 0 ≤ C₁ * ChaosF.likelihoodScale N := mul_nonneg hC₁ hp0
  have hXY : ∀ i : Fin N, ‖(Z u i).1 - (Z s₀ i).1‖ ≤ C₁ * ChaosF.likelihoodScale N * δ := fun i =>
    tri_path hN1 hζ (by linarith) hβ1 hZ hs hud hδ2 hdisp i
  have hFG : ∀ i : Fin N, ‖ChaosF.E f u (Z u i).1 - ChaosF.E f s₀ (Z s₀ i).1‖ ≤
      Cf * (C₁ * ChaosF.likelihoodScale N * δ) + Ct * δ := by
    intro i
    have h1 := hEb u hu s₀ hs0 (Z u i).1 (Z s₀ i).1
    have h2 : |u - s₀| ≤ δ := by rw [abs_of_nonneg (by linarith)]; exact hud
    have h3 := mul_le_mul_of_nonneg_left (hXY i) hCf
    have h4 := mul_le_mul_of_nonneg_left h2 hCt
    linarith
  have hq : (0 : ℝ) ≤ ChaosF.charge N := by unfold ChaosF.charge; positivity
  have hrc0 : (0 : ℝ) < (N : ℝ) ^ (-(31 / 50 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have key := tri_point hN1 K ((N : ℝ) ^ (-(31 / 50 : ℝ))) (ChaosF.charge N) (L₀ * N) hrc0
    (tri_rc_le_D hN1) hq hK (mul_nonneg hL₀ hNpos.le) hLip (fun i => (Z u i).1)
    (fun i => (Z s₀ i).1) (ChaosF.E f u) (ChaosF.E f s₀) (C₁ * ChaosF.likelihoodScale N) δ Cf Ct
    hB0 hδ0 hCt hXY hrc8 hFG
  beta_reduce at key
  have hLHS : ∑ i : Fin N, ‖∑ j ∈ (univ.erase i).filter
        (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
        ChaosF.charge N • K ((Z u i).1 - (Z u j).1) - ChaosF.E f u (Z u i).1‖ =
      ∑ i : Fin N, ‖(∑ j ∈ univ.erase i, (if (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖
        then ChaosF.charge N • K ((Z u i).1 - (Z u j).1) else 0)) - ChaosF.E f u (Z u i).1‖ := by
    simp only [Finset.sum_filter]
  have hW := tri_W hN1
  have hpq : ChaosF.likelihoodScale N ^ 2 * (ChaosF.charge N / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2)
      ≤ 4 * (N : ℝ) ^ (2 / 3 : ℝ) := tri_pq_le hN1
  have hbud := tri_budget (B := C₁ * ChaosF.likelihoodScale N) hN1 hL₀ hC₁ hCf hCt rfl hδ
  have hcenN : Cc * N * (N : ℝ) ^ (-(1 / 3 : ℝ)) = Cc * (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hW]; ring
  have hκN : ∑ i : Fin N, ∑ j ∈ univ.erase i, ChaosF.charge N *
      (if ‖(Z s₀ i).1 - (Z s₀ j).1‖ ≤ 2 * trfD N then
        8 / (max ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ‖(Z s₀ i).1 - (Z s₀ j).1‖) ^ 2 else 0)
      ≤ 5 * (Ca * (N : ℝ) ^ (2 / 3 : ℝ)) := by
    refine hκ.trans ?_
    rw [← hW]
    have h5 : (N : ℝ) ^ (2 / 3 : ℝ) + ChaosF.likelihoodScale N ^ 2 *
        (ChaosF.charge N / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2) ≤ 5 * (N : ℝ) ^ (2 / 3 : ℝ) := by
      linarith
    have := mul_le_mul_of_nonneg_left h5 hCa
    linarith
  rw [hLHS]
  refine le_trans key ?_
  linarith [hcen, hcenN, hκN, hbud]

theorem trj_far (T pad Cf cf a : ℝ) (ha : 0 < a) (hT : 0 < T) : TrjFarStmt T pad Cf cf a := by
  obtain ⟨C₁, hC₁, C₂, hC₂, N₁, hlga⟩ := lga_time T pad Cf cf (a + 3) (by linarith) hT
  obtain ⟨Cc, hCc, Nc, hcen⟩ := trf_centred T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Ca, hCa, Na, habs⟩ := trf_abs T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Ct, hCt, hEt⟩ := tri_E_all T pad Cf cf
  obtain ⟨L₀, hL₀, hLip⟩ := tri_trfK_lip'
  obtain ⟨Nn, hnum⟩ := Filter.eventually_atTop.1 (tri_num_eventual C₁)
  obtain ⟨Cfa, hCfa0, hCfaEq⟩ : ∃ Cfa : ℝ, 0 ≤ Cfa ∧ Cfa = |Cf| := ⟨_, abs_nonneg _, rfl⟩
  have hKpos : 0 < Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct := by
    have h1 := mul_nonneg hL₀ hC₁.le
    have h2 := mul_nonneg hCfa0 hC₁.le
    nlinarith
  refine ⟨(Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * T, mul_pos hKpos hT, 12,
    max (max (max N₁ Nc) (max Na Nn)) (max (⌈T⌉₊ + 2) 2), ?_⟩
  intro E hE hET N hN0 hN2
  subst hET
  simp only [max_le_iff] at hN0
  obtain ⟨⟨⟨hNlga, hNc⟩, ⟨hNa, hNn⟩⟩, ⟨hA, -⟩⟩ := hN0
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hdata := hE.data
  have hCfpos : 0 < Cf := hdata.C_pos
  have hNT : E.T + 2 ≤ (N : ℝ) := by
    have h2 : E.T ≤ (⌈E.T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈E.T⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at h3
    linarith
  obtain ⟨hnum1, hnum2, hnum3⟩ := hnum N hNn
  have hp1 : 1 ≤ ChaosF.likelihoodScale N := tri_p_one hN1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (N : ℝ) ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = C₁ * ChaosF.likelihoodScale N := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact Real.rpow_pos_of_pos hNpos _
  have hδinv : δ = (((N : ℝ)) ^ 10)⁻¹ := by
    rw [hδdef, show (-(10 : ℝ)) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  have hB0 : 0 ≤ B := by rw [hBdef]; have := ChaosF.likelihoodScale N; positivity
  -- the grid
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈E.T / δ⌉₊ := ⟨_, rfl⟩
  have hlM : ∀ l : ℕ, (l : ℝ) * δ ≤ E.T → l ≤ M := by
    intro l hl
    have h1 : (l : ℝ) ≤ E.T / δ := (le_div_iff₀ hδpos).2 (by linarith)
    rw [hMdef]; exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset ℝ, 𝒯 = (Finset.range (M + 1)).image (fun l : ℕ => min E.T ((l : ℝ) * δ)) :=
    ⟨_, rfl⟩
  -- the sets of the three estimates
  obtain ⟨G1, hG1⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∑ i : Fin N, ‖∑ j ∈ univ.erase i,
        ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E E.f s (Z i).1‖ ≤
          Cc * N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (fun s hs => by
      obtain ⟨G, hG1, hG2⟩ := hcen E.f hdata.toBaseData N hNc hN2 s hs
      exact ⟨G, hG1, hG2⟩)
  obtain ⟨G2, hG2⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∑ i : Fin N, ∑ j ∈ univ.erase i,
        ChaosF.charge N * triKap N ((Z i).1 - (Z j).1) ≤
          Ca * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + ChaosF.likelihoodScale N ^ 2 *
            (ChaosF.charge N / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2)))
    (fun s hs => by
      have hc2 : (N : ℝ) ^ (-(31 / 50 : ℝ)) / 2 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have := tri_rc_le_D hN1
        have := Real.rpow_nonneg hNpos.le (-(31 / 50 : ℝ))
        linarith
      obtain ⟨G, hG1, hG2⟩ := habs E.f hdata.toBaseData N hNa hN2 s hs ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2)
        hnum3 hc2 (triKap N) (triKap_meas N) (triKap_nonneg N) (triKap_symm N) (triKap_le N)
        (triKap_zero N)
      exact ⟨G, hG1, hG2⟩)
  obtain ⟨G3, hG3⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∀ i : Fin N, 1 + ‖(Z i).2‖ ≤ C₁ * ChaosF.likelihoodScale N)
    (fun s hs => by
      obtain ⟨G, hG⟩ := hlga E.f hdata.toBaseData N hNlga hN2 s
      obtain ⟨h1, h2⟩ := hG hs
      exact ⟨G, h1, fun Z hZ => (h2 Z hZ).1⟩)
  -- membership of the grid times
  have hmemI : ∀ l : ℕ, min E.T ((l : ℝ) * δ) ∈ Icc 0 E.T := fun l =>
    ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le), min_le_left _ _⟩
  have hβE : 7 / 10 ≤ E.β := hE.beta.1
  have hβE1 : E.β ≤ 1 := by linarith [hE.beta.2]
  have hεpos : 0 < ChaosF.coreRadius E.β N := Real.rpow_pos_of_pos hNpos _
  have hεle : ChaosF.coreRadius E.β N ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) := tri_eps_le hN1 hβE
  have hKfar : ∀ x : ChaosF.Pos, (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖x‖ → E.K N x = (‖x‖ ^ 3)⁻¹ • x :=
    fun x hx => trn_coreForce_far hE.cut hεpos (hεle.trans hx)
  have hEb : ∀ u ∈ Icc (0 : ℝ) E.T, ∀ s ∈ Icc (0 : ℝ) E.T, ∀ X Y : ChaosF.Pos,
      ‖ChaosF.E E.f u X - ChaosF.E E.f s Y‖ ≤ Cfa * ‖X - Y‖ + Ct * |u - s| := by
    intro u hu s hs X Y
    have h := hEt E.f hdata.toBaseData u hu s hs X Y
    have h2 : Cf * ‖X - Y‖ ≤ Cfa * ‖X - Y‖ := by
      rw [hCfaEq]; exact mul_le_mul_of_nonneg_right (le_abs_self Cf) (norm_nonneg _)
    linarith
  refine ⟨𝒯, fun s => G1 s ∩ G2 s ∩ G3 s, ?_, ?_, ?_⟩
  · -- cardinality
    have hcard : 𝒯.card ≤ M + 1 := by
      rw [h𝒯]
      have := Finset.card_image_le (s := Finset.range (M + 1))
        (f := fun l : ℕ => min E.T ((l : ℝ) * δ))
      simpa using this
    have hMr : (M : ℝ) ≤ E.T / δ + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hT.le hδpos.le)
      rw [hMdef]; linarith
    have hTd : E.T / δ = E.T * (N : ℝ) ^ 10 := by rw [hδinv, div_inv_eq_mul]
    have h2 : (𝒯.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard
    have hN10 : (0 : ℝ) ≤ (N : ℝ) ^ 10 := by positivity
    have hsq : E.T + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN10' : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (𝒯.card : ℝ) ≤ E.T * (N : ℝ) ^ 10 + 2 := by rw [hTd] at hMr; linarith
    have : (N : ℝ) ^ (12 : ℕ) = (N : ℝ) ^ 10 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg hN10 (sub_nonneg.2 hsq)]
  · intro s hs
    rw [h𝒯] at hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    have hsI := hmemI l
    obtain ⟨h1, -⟩ := hG1 _ hsI
    obtain ⟨h2, -⟩ := hG2 _ hsI
    obtain ⟨h3, -⟩ := hG3 _ hsI
    exact ⟨hsI, tri_sg_three hp1 h1 h2 h3⟩
  · intro te hte Z hZsol hZG
    obtain ⟨l0, hl0⟩ := hte
    rw [← hδdef] at hl0
    have hte0 : 0 ≤ te := by
      rw [hl0]; exact le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le)
    have hteT : te ≤ E.T := by rw [hl0]; exact min_le_left _ _
    have hpointwise : ∀ u ∈ Set.uIoc (0 : ℝ) te,
        ‖∑ i : Fin N, ‖∑ j ∈ (univ.erase i).filter
          (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
          ChaosF.charge N • E.K N ((Z u i).1 - (Z u j).1) - ChaosF.E E.f u (Z u i).1‖‖ ≤
        (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      intro u hu
      rw [Set.uIoc_of_le hte0] at hu
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      have huI : u ∈ Icc (0 : ℝ) E.T := ⟨hu.1.le, hu.2.trans hteT⟩
      obtain ⟨l, hl1, hl2, -⟩ := lgc_floor δ hδpos u E.T huI
      have hlE : (l : ℝ) * δ ≤ E.T := hl1.trans huI.2
      have hs₀eq : min E.T ((l : ℝ) * δ) = (l : ℝ) * δ := min_eq_right hlE
      have hs₀mem : min E.T ((l : ℝ) * δ) ∈ 𝒯 := by
        rw [h𝒯]
        exact Finset.mem_image.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le (hlM l hlE)), rfl⟩
      have hs₀le : min E.T ((l : ℝ) * δ) ≤ te := by rw [hs₀eq]; exact hl1.trans hu.2
      have hZs := hZG _ hs₀mem hs₀le
      rw [hs₀eq] at hZs
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hZs
      have hs0 : (l : ℝ) * δ ∈ Icc (0 : ℝ) E.T := ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, hlE⟩
      have hcen := (hG1 _ hs0).2 _ hz1
      have hκ := (hG2 _ hs0).2 _ hz2
      have hdisp := (hG3 _ hs0).2 _ hz3
      have hudB : u - (l : ℝ) * δ ≤ δ := by
        have h := hl2
        linarith [show ((l : ℝ) + 1) * δ = (l : ℝ) * δ + δ by ring]
      exact tri_pointwise (Cf := Cfa) hN1 hE.cut hβE hβE1 hZsol.2 (E.K N) hKfar E.f hCfa0 hCt hL₀
        hC₁.le hCa.le hEb (hLip N hN1) hδdef
        (by rw [hδdef]; exact hnum1)
        (by rw [hδdef, ← mul_assoc]; exact hnum2)
        hl1 hudB hs0 huI hcen hκ hdisp
    have hK0 : (0 : ℝ) ≤ Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct := by
      have h1 : 0 ≤ L₀ * C₁ := mul_nonneg hL₀ hC₁.le
      have h2 : 0 ≤ Cfa * C₁ := mul_nonneg hCfa0 hC₁.le
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpointwise
    refine le_trans (le_trans (Real.le_norm_self _) h1) ?_
    rw [sub_zero, abs_of_nonneg hte0]
    have hW' := tri_W hN1
    have hmul := mul_le_mul_of_nonneg_left hteT
      (mul_nonneg hK0 (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ)))
    calc _ ≤ (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) * E.T := hmul
      _ = (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * E.T * N * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [hW']; ring

end ChaosF.Proofs
