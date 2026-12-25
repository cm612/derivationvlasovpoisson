module

public import ChaosF.Section3.Proofs.CpBalB3

/-! # Part F, Section 3: the integral of one slab derivative (FILE CpBalB3b, prefix `cp_`)

`cp_ind`: the integral over `[0, t]` of the indicator of `[p, q)` of an interval integrable
function is the integral over `[p, q]`. `cp_one`: the integral over `[0, t]` of the slab derivative
of one slab, restricted to the times after the entry time `e`, is at most `2 C Λ s² / U`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Integral of an indicator of `[p, q)` over `[0, t]`. -/
lemma cp_ind {p q t : ℝ} (g : ℝ → ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (hg : IntervalIntegrable g volume p q) :
    IntervalIntegrable ((Ico p q).indicator g) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, (Ico p q).indicator g u = ∫ u in p..q, g u := by
  have ht0 : 0 ≤ t := hp.trans (hpq.trans hqt)
  have hgI : IntegrableOn g (Ioc p q) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).1 hg
  have hgI' : IntegrableOn g (Ico p q) := hgI.congr_set_ae Ico_ae_eq_Ioc
  have hind : IntegrableOn ((Ico p q).indicator g) (Icc 0 t) := by
    have h1 : IntegrableOn ((Ico p q).indicator g) (Ico p q) :=
      hgI'.congr_fun (fun x hx => (indicator_of_mem hx g).symm) measurableSet_Ico
    exact h1.of_forall_sdiff_eq_zero measurableSet_Icc
      (fun (x : ℝ) (hx : x ∈ Icc 0 t \ Ico p q) => indicator_of_notMem hx.2 g)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 hind, ?_⟩
  have hsub : Ico p q ⊆ Icc 0 t := fun (x : ℝ) (hx : x ∈ Ico p q) =>
    ⟨hp.trans hx.1, hx.2.le.trans hqt⟩
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc 0 t \ Ico p q → (Ico p q).indicator g x = 0 :=
    Eventually.of_forall fun (x : ℝ) (hx : x ∈ Icc 0 t \ Ico p q) => indicator_of_notMem hx.2 g
  rw [intervalIntegral.integral_of_le ht0, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub hae,
    setIntegral_congr_fun measurableSet_Ico (fun x hx => indicator_of_mem hx g),
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hpq]

/-- The restriction of a slab family to one of its slabs. -/
lemma cp_Slabs_single {ε U w : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ} (hS : cp_Slabs ε U w M σ σ' a)
    {m : ℕ} (hm : m ∈ M) : cp_Slabs ε U w {m} σ σ' a :=
  ⟨hS.pos, fun k hk => by
      rw [Finset.mem_singleton] at hk
      subst hk
      exact hS.slab _ hm,
    fun k hk k' hk' hne => by
      rw [Finset.mem_singleton] at hk hk'
      exact absurd (hk.trans hk'.symm) hne⟩

/-- Continuity of the one-slab sum along a path. -/
lemma cp_slabF_path_contOn {ε U s w a1 σ1 : ℝ} (hε : 0 < ε) (hU : U ≠ 0) (C : Finset cp_Lat)
    (X V : cp_Lat → ℝ → Pos) {p q : ℝ} (hX : ∀ e ∈ C, ContinuousOn (X e) (Icc p q))
    (hV : ∀ e ∈ C, ContinuousOn (V e) (Icc p q)) (x v : ℝ → Pos)
    (hxc : ContinuousOn x (Icc p q)) (hvc : ContinuousOn v (Icc p q)) :
    ContinuousOn (fun u => cp_slabF ε U s w a1 σ1 C X V u (x u) (v u)) (Icc p q) := by
  unfold cp_slabF
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun e he => ?_)
  have hc : Continuous (cp_Psi ε U a1 w σ1 e) :=
    (cp_Psi_smooth hε hU a1 w σ1 e).continuous
  exact hc.comp_continuousOn ((continuousOn_id.prodMk ((hX e he).prodMk (hV e he))).prodMk
    (hxc.prodMk hvc))

/-- **cp_one**: the integral over `[0, t]` of one slab derivative, restricted to the times
`u ∈ [σ m, σ' m)` with `u ≥ e`, is interval integrable and at most `2 C Λ s² / U`. -/
theorem cp_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U s w Vb Λ R L A t e : ℝ) (m : ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (x v a0 : ℝ → Pos)
    (J : Finset ℝ),
    cp_Slabs ε U w {m} σ σ' a → 0 ≤ t → 0 ≤ σ m → σ' m ≤ t → 0 ≤ Vb → 1 ≤ Λ →
    1 + Real.log (2 + 4 * R / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
    (∀ u ∈ Icc 0 t, ‖x u‖ ≤ R) → (∀ u ∈ Icc 0 t, ‖a0 u‖ ≤ A) →
    (∀ e' ∈ 𝒞 m, ContinuousOn (X m e') (Icc 0 t)) →
    (∀ e' ∈ 𝒞 m, ContinuousOn (V m e') (Icc 0 t)) →
    ContinuousOn x (Icc 0 t) → ContinuousOn v (Icc 0 t) →
    (∀ u ∈ Icc 0 t, ∀ e' ∈ 𝒞 m, ‖X m e' u‖ ≤ R) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e' ∈ 𝒞 m, HasDerivAt (X m e') (Xd m e' u) u) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e' ∈ 𝒞 m, HasDerivAt (V m e') (Vd m e' u) u) →
    (∀ u ∈ Ioo 0 t, u ∉ J → HasDerivAt x (v u) u) →
    (∀ u ∈ Ioo 0 t, u ∉ J → HasDerivAt v (a0 u) u) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e' ∈ 𝒞 m, ‖Vd m e' u‖ ≤ Vb) →
    (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e' ∈ 𝒞 m, 16 * Λ * ‖Xd m e' u - V m e' u‖ ≤ U / 8) →
    (∀ u ∈ Icc 0 t, ∀ e' ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e').2 - V m e' u‖) →
    IntervalIntegrable (fun u => if e ≤ u ∧ u ∈ Ico (σ m) (σ' m) then
        cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u) else 0) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, (if e ≤ u ∧ u ∈ Ico (σ m) (σ' m) then
        cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u) else 0)
        ≤ 2 * C * Λ * s ^ 2 / U := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_slabF_bound_Icc
  refine ⟨Cb, hCb0, ?_⟩
  intro ε U s w Vb Λ R L A t e m σ σ' a 𝒞 X V Xd Vd x v a0 J hS ht0 hσ0 hσt hVb hΛ1 hΛ hL
    hxR hacc hXc hVc hxc hvc hXR hXd hVd hxd hvd hVdb hdev hsel
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hΛ0 : 0 ≤ Λ := by linarith
  have hbd : 0 ≤ 2 * Cb * Λ * s ^ 2 / U :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCb0) hΛ0) (sq_nonneg s)) hU.le
  have hslab : σ m ≤ σ' m := (hS.slab m (Finset.mem_singleton_self m)).1
  set p : ℝ := max (σ m) e with hp_def
  set q : ℝ := σ' m with hq_def
  have hp0 : 0 ≤ p := le_max_of_le_left hσ0
  have hσp : σ m ≤ p := le_max_left _ _
  have hsubset : Icc p q ⊆ Icc 0 t := fun u hu => ⟨hp0.trans hu.1, hu.2.trans hσt⟩
  have hsub' : ∀ u ∈ Ioo p q, u ∈ Ioo 0 t := fun u hu =>
    ⟨lt_of_le_of_lt hp0 hu.1, lt_of_lt_of_le hu.2 hσt⟩
  have hpt : (fun u => if e ≤ u ∧ u ∈ Ico (σ m) (σ' m) then
        cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u) else 0)
      = (Ico p q).indicator (fun u => cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u)) := by
    funext u
    simp only [Set.indicator_apply, mem_Ico, hp_def, hq_def, max_le_iff]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hpt]
  by_cases hqp : q ≤ p
  · have hempty : Ico p q = ∅ := Set.Ico_eq_empty (not_lt.2 hqp)
    rw [hempty, Set.indicator_empty]
    refine ⟨intervalIntegrable_const, ?_⟩
    simpa using hbd
  · rw [not_le] at hqp
    have hpq : p ≤ q := hqp.le
    have hlt : σ m < σ' m := lt_of_le_of_lt hσp hqp
    have hXp : ∀ e' ∈ 𝒞 m, ContinuousOn (X m e') (Icc p q) :=
      fun e' he' => (hXc e' he').mono hsubset
    have hVp : ∀ e' ∈ 𝒞 m, ContinuousOn (V m e') (Icc p q) :=
      fun e' he' => (hVc e' he').mono hsubset
    have hFc : ContinuousOn (fun u => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u))
        (Icc p q) :=
      cp_slabF_path_contOn hε hU.ne' (𝒞 m) (X m) (V m) hXp hVp x v
        (hxc.mono hsubset) (hvc.mono hsubset)
    have hFd : ∀ u ∈ Ioo p q, u ∉ J → HasDerivAt
        (fun u => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u))
        (cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u)) u := by
      intro u hu huJ
      have hu1 : u ∈ Ioo (σ m) (σ' m) := ⟨lt_of_le_of_lt hσp hu.1, hu.2⟩
      exact cp_slab_hasDerivAt hε hU m σ σ' a 𝒞 X V Xd Vd u x v (a0 u) hu1
        (hXd u (hsub' u hu) huJ) (hVd u (hsub' u hu) huJ) (hxd u (hsub' u hu) huJ)
        (hvd u (hsub' u hu) huJ)
    obtain ⟨C4, Cg, hlow⟩ := cp_slabD_lower
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ u ∈ Ioo p q, u ∉ J →
        -K ≤ cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u) :=
      ⟨_, fun u hu huJ => hlow ε U s w Vb Λ R L A m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u) hS
        hVb hΛ1 hΛ hL (hxR u (Ioo_subset_Icc_self (hsub' u hu)))
        ⟨lt_of_le_of_lt hσp hu.1, hu.2⟩
        (fun e' he' => hXd u (hsub' u hu) huJ e' he') (fun e' he' => hVd u (hsub' u hu) huJ e' he')
        (fun e' he' => hVdb u (hsub' u hu) huJ e' he') (fun e' he' => hdev u (hsub' u hu) huJ e' he')
        (fun e' he' => hsel u (Ioo_subset_Icc_self (hsub' u hu)) e' he')
        (fun e' he' => hXR u (Ioo_subset_Icc_self (hsub' u hu)) e' he')
        (hacc u (Ioo_subset_Icc_self (hsub' u hu)))⟩
    have hDint : IntervalIntegrable
        (fun u => cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u)) volume p q :=
      cp_L1 (F := fun u => cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u))
        (G := fun u => cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u) (a0 u))
        (J := J) (K := K) hpq hFc (fun u hu huJ => ⟨hFd u hu huJ, hK u hu huJ⟩)
    obtain ⟨hintI, hintEq⟩ := cp_ind (fun u => cp_slabD ε U s w m σ σ' a 𝒞 X V Xd Vd u (x u) (v u)
      (a0 u)) hp0 hpq hσt hDint
    refine ⟨hintI, ?_⟩
    rw [hintEq, cp_slab_ftc hε hU m σ σ' a 𝒞 X V Xd Vd x v a0 J hpq hσp le_rfl hXp hVp
      (hxc.mono hsubset) (hvc.mono hsubset)
      (fun u hu huJ e' he' => hXd u (hsub' u hu) huJ e' he')
      (fun u hu huJ e' he' => hVd u (hsub' u hu) huJ e' he')
      (fun u hu huJ => hxd u (hsub' u hu) huJ) (fun u hu huJ => hvd u (hsub' u hu) huJ) hDint]
    have hB : ∀ u ∈ Icc p q, |cp_slabF ε U s w (a m) (σ m) (𝒞 m) (X m) (V m) u (x u) (v u)|
        ≤ Cb * Λ * s ^ 2 / U := by
      intro u hu
      have hu' : u ∈ Icc (σ m) (σ' m) := ⟨hσp.trans hu.1, hu.2⟩
      exact hCb ε U w s m σ σ' a 𝒞 X V Λ R u (x u) (v u) hS hlt hΛ (hxR u (hsubset hu))
        (fun e' he' => (hXc e' he').mono (fun y hy => ⟨hσ0.trans hy.1, hy.2.trans hσt⟩))
        (fun e' he' => (hVc e' he').mono (fun y hy => ⟨hσ0.trans hy.1, hy.2.trans hσt⟩))
        (fun y hy e' he' => hXR y ⟨hσ0.trans hy.1, hy.2.trans hσt⟩ e' he') hu'
    have h1 := abs_le.1 (hB q ⟨hpq, le_rfl⟩)
    have h2 := abs_le.1 (hB p ⟨le_rfl, hpq⟩)
    have e2 : 2 * Cb * Λ * s ^ 2 / U = 2 * (Cb * Λ * s ^ 2 / U) := by ring
    rw [e2]
    linarith [h1.1, h1.2, h2.1, h2.2]

end ChaosF.Proofs
