module

public import ChaosF.Section3.Proofs.RegCross

/-! # Part F, Section 3: the single-pair bound for displaced targets (prefix `dp_`)

`dp_single`: for two labels `i`, `j` (not secondary, `i ∉ grp j`) and a measurable set `Q` of times before both entries and
with `r ≤ b`, the impulse `∫_Q F i j` is at most `16π (charge/ε)/U` for every lower bound `U` of the initial relative speed,
and the part of it at distance at least `ρ` is at most `32π charge/(ρ U)`.  Unlike `rx_pair`, the partner need not be regular
in the sense of `H.partners`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- `sc (eUm) n ≤ sc eU n` for `n ≥ 1`. -/
lemma dp_eUm_le {n : ℕ} (hn : 1 ≤ n) : sc eUm n ≤ sc eU n := by
  have hx : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ lStar * eP := by unfold lStar eP eta; norm_num
  have he : eUm ≤ eU := by unfold eUm; linarith
  exact Real.rpow_le_rpow_of_exponent_le hx he

/-- The entry times are nonnegative. -/
lemma dp_entry_nonneg (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) (j : Fin N) :
    0 ≤ H.entry D j := by
  unfold Entries.entry
  split_ifs
  · exact le_rfl
  · apply Real.sInf_nonneg
    rintro x (hx | ⟨i, hi, -, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      linarith [hD.range.1]
    · exact (hH.range i hi).1

/-- The velocity of the projection: the projected relative velocity of the marks is positive. -/
lemma dp_dir (w0 : Pos) (h0 : 0 < ‖w0‖) : ∃ e : Pos, ‖e‖ = 1 ∧ inner ℝ w0 e = ‖w0‖ := by
  refine ⟨‖w0‖⁻¹ • w0, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- A lower bound for the projected velocity from a bound on its change. -/
lemma dp_lower (w0 w e : Pos) (he : ‖e‖ = 1) (hwe : inner ℝ w0 e = ‖w0‖) (h : ‖w - w0‖ ≤ ‖w0‖ / 2) :
    ‖w0‖ / 2 ≤ inner ℝ w e := by
  have hsplit : inner ℝ w e = inner ℝ w0 e + inner ℝ (w - w0) e := by
    rw [← inner_add_left]; congr 1; abel
  have hc := abs_real_inner_le_norm (w - w0) e
  rw [he, mul_one] at hc
  have := (abs_le.1 (hc.trans h)).1
  linarith

/-- The projection of the relative position is differentiable, with the projected relative velocity as derivative. -/
lemma dp_proj (D : Block N) (hD : D.Physical T pad f) (i j : Fin N) (e : Pos) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ D.tf) :
    (∀ x ∈ Icc a b, HasDerivWithinAt (fun u => inner ℝ ((D.γ u i).1 - (D.γ u j).1) e)
        (inner ℝ ((D.γ x i).2 - (D.γ x j).2) e) (Icc a b) x) ∧
      ContinuousOn (fun u => inner ℝ ((D.γ u i).2 - (D.γ u j).2) e) (Icc a b) := by
  have hsub : Icc a b ⊆ Icc 0 D.tf := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun u => inner ℝ ((D.γ u i).1 - (D.γ u j).1) e)
      (inner ℝ ((D.γ x i).2 - (D.γ x j).2) e) (Icc a b) x := by
    intro x hx
    have hxT := hsub hx
    have hpi := hD.system.position i (Finset.mem_univ i) x hxT
    have hpj := hD.system.position j (Finset.mem_univ j) x hxT
    have hz := (hpi.sub hpj).mono hsub
    have hin := hz.inner ℝ (hasDerivWithinAt_const x (Icc a b) e)
    refine HasDerivWithinAt.congr_deriv hin ?_
    simp
  refine ⟨hd, ?_⟩
  have hWon : ContinuousOn (fun u => (D.γ u i).2 - (D.γ u j).2) (Icc a b) := by
    intro x hx
    have hxT := hsub hx
    exact ((hD.system.velocity i (Finset.mem_univ i) x hxT).continuousWithinAt.sub
      (hD.system.velocity j (Finset.mem_univ j) x hxT).continuousWithinAt).mono hsub
  exact ContinuousOn.inner hWon continuousOn_const

/-- The pointwise bound of the force by the projection, on the set where the distance is at least `ρ`. -/
lemma dp_pt (ε ρ R s q : ℝ) (hε : 0 ≤ ε) (hρ : 0 < ρ) (hR : ρ ≤ R) (hs : |s| ≤ R) (hq : 0 ≤ q) :
    q * (8 / (ε + R) ^ 2) ≤ q * (16 / (ρ ^ 2 + s ^ 2)) := by
  apply mul_le_mul_of_nonneg_left _ hq
  have hR0 : 0 ≤ R := hρ.le.trans hR
  have hs2 : s ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have hρ2 : ρ ^ 2 ≤ R ^ 2 := by nlinarith
  have hεR : R ^ 2 ≤ (ε + R) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (add_pos_of_pos_of_nonneg (pow_pos hρ 2) (sq_nonneg s))]
  nlinarith

/-- The force between two labels, in terms of the cut-off force. -/
lemma dp_F_bound (D : Block N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (u : ℝ) (i j : Fin N) :
    D.F u i j ≤ charge N * (8 / (D.ε + D.r u i j) ^ 2) := by
  show charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)‖ ≤ _
  have hz := coreForce_le_softened_proof D.ζ hD.cut (block_eps_pos D hn) ((D.γ u i).1 - (D.γ u j).1)
  have hr : D.r u i j = ‖(D.γ u i).1 - (D.γ u j).1‖ := rfl
  rw [hr]
  exact mul_le_mul_of_nonneg_left hz (by unfold charge; positivity)

/-- The continuous part of the integrand on the set of times where the distance is at least `ρ`. -/
lemma dp_meas (D : Block N) (hD : D.Physical T pad f) (i j : Fin N) (ρ : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ D.tf) (Q : Set ℝ) (hQ : MeasurableSet Q) (hQab : Q ⊆ Icc a b) :
    MeasurableSet (Q ∩ {u | ρ ≤ D.r u i j}) := by
  have hsub : Icc a b ⊆ Icc 0 D.tf := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hcx : ContinuousOn (fun u => (D.γ u i).1 - (D.γ u j).1) (Icc a b) :=
    ((phys_gamma D hD i).mono hsub).sub ((phys_gamma D hD j).mono hsub)
  have hcr : ContinuousOn (fun u => D.r u i j) (Icc a b) := hcx.norm
  have hcl : IsClosed (Icc a b ∩ (fun u => D.r u i j) ⁻¹' Ici ρ) :=
    hcr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have e : Q ∩ {u | ρ ≤ D.r u i j} = Q ∩ (Icc a b ∩ (fun u => D.r u i j) ⁻¹' Ici ρ) := by
    ext u
    constructor
    · rintro ⟨hu, hr⟩
      exact ⟨hu, hQab hu, by simpa using hr⟩
    · rintro ⟨hu, -, hr⟩
      exact ⟨hu, by simpa using hr⟩
  rw [e]
  exact hQ.inter hcl.measurableSet

/-- **Single pair, displaced targets** (`dp_single`). -/
theorem dp_single {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {t : ℝ} (ht0 : 0 ≤ t) (htf : t ≤ D.tf) (i j : Fin n)
    (hi : D.kind i ≠ .secondary) (hj : D.kind j ≠ .secondary) (hij : i ∉ D.grp j)
    (U : ℝ) (hU : sc eU n ≤ U) (hUw : U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖)
    (Q : Set ℝ) (hQ : MeasurableSet Q) (hQt : Q ⊆ Icc 0 t)
    (hQe : ∀ u ∈ Q, u ≤ H.entry D i ∧ u ≤ H.entry D j ∧ D.r u i j ≤ sc eb n) :
    (∫ u in Q, D.F u i j) ≤ 16 * Real.pi * (charge n / D.ε) / U ∧
      ∀ ρ : ℝ, 0 < ρ → (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j) ≤ 32 * Real.pi * charge n / (ρ * U) := by
  have hn1 : 1 ≤ n := by omega
  have hε : 0 < D.ε := block_eps_pos D hn
  have hcharge : 0 ≤ charge n := by unfold charge; positivity
  have hUpos : 0 < U := lt_of_lt_of_le (rs_sc_pos _ n hn1) hU
  have hu₀ : 0 < ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := lt_of_lt_of_le hUpos hUw
  -- the integration window `[0, m]` contains `Q`
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = min t (min (H.entry D i) (H.entry D j)) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm_def]
    exact le_min ht0 (le_min (dp_entry_nonneg D H hD hH i) (dp_entry_nonneg D H hD hH j))
  have hmt : m ≤ D.tf := by rw [hm_def]; exact (min_le_left _ _).trans htf
  have hmsub : Icc 0 m ⊆ Icc 0 D.tf := fun x hx => ⟨hx.1, hx.2.trans hmt⟩
  have hQm : Q ⊆ Icc 0 m := by
    intro u hu
    refine ⟨(hQt hu).1, ?_⟩
    rw [hm_def]
    exact le_min (hQt hu).2 (le_min (hQe u hu).1 (hQe u hu).2.1)
  -- the velocity bound on `[0, m]`
  have hvel : ∀ u ∈ Icc 0 m, ‖((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ / 2 := by
    intro u hu
    have hu' : u ∈ Icc 0 D.tf := hmsub hu
    have hui : u ≤ H.entry D i := by
      have := hu.2; rw [hm_def] at this; exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
    have huj : u ≤ H.entry D j := by
      have := hu.2; rw [hm_def] at this; exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := rp_pair hC hn1 hsm D H hH hD hpad hu' i j hui huj
    have h2 := dp_eUm_le (n := n) hn1
    have h3 : sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := h2.trans (hU.trans hUw)
    have h4 : 0 ≤ sc eUm n := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      unfold sc; exact (Real.rpow_pos_of_pos this _).le
    linarith
  -- the first bound
  have hFc : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := phys_F D hD hn i j
  have hFint : IntegrableOn (fun u => D.F u i j) (Icc 0 m) := (hFc.mono hmsub).integrableOn_Icc
  have hFnn : ∀ u, 0 ≤ D.F u i j := fun u => by
    show 0 ≤ charge n * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)‖
    exact mul_nonneg hcharge (norm_nonneg _)
  have hpart1 : (∫ u in Q, D.F u i j) ≤ ∫ u in Icc 0 m, D.F u i j :=
    setIntegral_mono_set hFint (Filter.Eventually.of_forall fun u => hFnn u)
      (Filter.Eventually.of_forall fun u => fun hu => hQm hu)
  have hint1 : (∫ u in Icc 0 m, D.F u i j) = ∫ u in (0 : ℝ)..m, D.F u i j := by
    rw [intervalIntegral.integral_of_le hm0, integral_Icc_eq_integral_Ioc]
  have hrs := rs_integral_F hn1 D hD i j hu₀ le_rfl hm0 hmt rfl hvel
  have hnum : 0 ≤ 16 * Real.pi * (charge n / D.ε) := by
    have : 0 ≤ charge n / D.ε := div_nonneg hcharge hε.le
    positivity
  have hpart1' : (∫ u in Q, D.F u i j) ≤ 16 * Real.pi * (charge n / D.ε) / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
    rw [hint1] at hpart1
    exact hpart1.trans hrs
  refine ⟨hpart1'.trans (div_le_div_of_nonneg_left hnum hUpos hUw), ?_⟩
  -- the second bound: the part at distance at least `ρ`
  intro ρ hρ
  obtain ⟨e, he1, he2⟩ := dp_dir _ hu₀
  obtain ⟨hds, hsc'⟩ := dp_proj D hD i j e le_rfl hmt
  set s : ℝ → ℝ := fun u => inner ℝ ((D.γ u i).1 - (D.γ u j).1) e with hs_def
  set s' : ℝ → ℝ := fun u => inner ℝ ((D.γ u i).2 - (D.γ u j).2) e with hs'_def
  have hsc : ContinuousOn s (Icc 0 m) := fun x hx => (hds x hx).continuousWithinAt
  -- the projected velocity is at least `‖w0‖ / 2`
  have hproj : ∀ u ∈ Icc 0 m, ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ / 2 ≤ s' u := fun u hu =>
    dp_lower _ _ e he1 he2 (hvel u hu)
  set G : ℝ → ℝ := fun u => charge n * (16 / (ρ ^ 2 + s u ^ 2)) with hG_def
  have hG0 : ∀ u, 0 ≤ G u := fun u => by
    simp only [hG_def]; exact mul_nonneg hcharge (div_nonneg (by norm_num) (by positivity))
  have hGc : ContinuousOn G (Icc 0 m) :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add (hsc.pow 2))
      (fun x _ => by positivity))
  have hGint : IntegrableOn G (Icc 0 m) := hGc.integrableOn_Icc
  -- pointwise domination on the set of distance at least `ρ`
  have hpt : ∀ u ∈ Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j ≤ G u := by
    rintro u ⟨-, hr⟩
    have hs_le : |s u| ≤ D.r u i j := by
      have := abs_real_inner_le_norm ((D.γ u i).1 - (D.γ u j).1) e
      rw [he1, mul_one] at this
      exact this
    have hb := dp_F_bound D hD hn u i j
    exact hb.trans (dp_pt D.ε ρ (D.r u i j) (s u) (charge n) hε.le hρ hr hs_le hcharge)
  have hQsub : Q ∩ {u | ρ ≤ D.r u i j} ⊆ Icc 0 m := fun u hu => hQm hu.1
  have hpart2a : (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j) ≤ ∫ u in Q ∩ {u | ρ ≤ D.r u i j}, G u :=
    setIntegral_mono_on (hFint.mono_set hQsub) (hGint.mono_set hQsub) (dp_meas D hD i j ρ le_rfl hmt Q hQ hQm) hpt
  have hpart2b : (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, G u) ≤ ∫ u in Icc 0 m, G u :=
    setIntegral_mono_set hGint (Filter.Eventually.of_forall fun u => hG0 u)
      (Filter.Eventually.of_forall fun u => fun hu => hQsub hu)
  have hint2 : (∫ u in Icc 0 m, G u) = ∫ u in (0 : ℝ)..m, G u := by
    rw [intervalIntegral.integral_of_le hm0, integral_Icc_eq_integral_Ioc]
  -- the bound by the arctangent: `1/(ρ²+s²) ≤ (2/u₀) s'/(ρ²+s²)`
  have hpoint : ∀ u ∈ Icc 0 m, G u ≤ (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) *
      (s' u / (ρ ^ 2 + s u ^ 2)) := by
    intro u hu
    have hpos : 0 < ρ ^ 2 + s u ^ 2 := by positivity
    have key : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * s' u := by linarith [hproj u hu]
    have hsub0 : 0 ≤ (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (s' u / (ρ ^ 2 + s u ^ 2)) -
        G u := by
      have e1 : (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (s' u / (ρ ^ 2 + s u ^ 2)) -
          G u = charge n * (2 * s' u - ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * 16 /
            (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ * (ρ ^ 2 + s u ^ 2)) := by
        simp only [hG_def]
        field_simp
        ring
      rw [e1]
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg hcharge (by linarith)) (by norm_num)
      · exact (mul_pos hu₀ hpos).le
    linarith
  have hcont' : ContinuousOn (fun u => s' u / (ρ ^ 2 + s u ^ 2)) (Icc 0 m) :=
    hsc'.div (continuousOn_const.add (hsc.pow 2)) (fun x _ => by positivity)
  have hint3 : (∫ u in (0 : ℝ)..m, G u) ≤ ∫ u in (0 : ℝ)..m,
      (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (s' u / (ρ ^ 2 + s u ^ 2)) :=
    intervalIntegral.integral_mono_on hm0 (hGc.intervalIntegrable_of_Icc hm0)
      ((continuousOn_const.mul hcont').intervalIntegrable_of_Icc hm0) hpoint
  have hFTC := rs_arctan_FTC hρ s s' hm0 hds hsc'
  have harc : (Real.arctan (s m / ρ) - Real.arctan (s 0 / ρ)) / ρ ≤ Real.pi / ρ :=
    div_le_div_of_nonneg_right (by linarith [Real.arctan_lt_pi_div_two (s m / ρ),
      Real.neg_pi_div_two_lt_arctan (s 0 / ρ)]) hρ.le
  have hq32 : 0 ≤ 32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by positivity
  have hfin : (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j) ≤
      (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (Real.pi / ρ) := by
    calc (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j)
        ≤ ∫ u in Q ∩ {u | ρ ≤ D.r u i j}, G u := hpart2a
      _ ≤ ∫ u in Icc 0 m, G u := hpart2b
      _ = ∫ u in (0 : ℝ)..m, G u := hint2
      _ ≤ ∫ u in (0 : ℝ)..m, (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (s' u / (ρ ^ 2 + s u ^ 2)) :=
          hint3
      _ = (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * ∫ u in (0 : ℝ)..m, s' u / (ρ ^ 2 + s u ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ = (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) *
            ((Real.arctan (s m / ρ) - Real.arctan (s 0 / ρ)) / ρ) := by rw [hFTC]
      _ ≤ (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (Real.pi / ρ) :=
          mul_le_mul_of_nonneg_left harc hq32
  have h32 : 0 ≤ 32 * charge n := by positivity
  calc (∫ u in Q ∩ {u | ρ ≤ D.r u i j}, D.F u i j)
      ≤ (32 * charge n / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) * (Real.pi / ρ) := hfin
    _ ≤ (32 * charge n / U) * (Real.pi / ρ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h32 hUpos hUw) (by positivity)
    _ = 32 * Real.pi * charge n / (ρ * U) := by ring


/-- **Separation** (`dp_sep`): two labels, not secondary and not in the same group, which are close (`r ≤ sc eb`) before
both entries, have initial relative speed at least `10 sc eU`. -/
theorem dp_sep (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad → H.IsHistory D →
      ∀ i j : Fin n, D.kind i ≠ Cls.secondary → D.kind j ≠ Cls.secondary → i ∉ D.grp j →
      ∀ u ∈ Icc 0 D.tf, u ≤ H.entry D i → u ≤ H.entry D j → D.r u i j ≤ sc eb n →
        10 * sc eU n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  have hA : eH < eU := by simp only [eH, eU, eta]; norm_num
  have hB : eH + eD EStar < eB EStar := by simp only [eH, eD, eB, ed0, eb, EStar, eP, eta]; norm_num
  have hE : eb ≤ eB EStar := by simp only [eB, EStar, eP, eb, eta]; norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small (eH + eD EStar) (eB EStar) 16 9 hB (by norm_num) (by norm_num)
  obtain ⟨N₂, h2⟩ := rg_pow_small eH eU (4 * max Cf 0) 10 hA (by positivity) (by norm_num)
  refine ⟨max 1 (max N₁ N₂), fun f hC n hn D H hD hpad hH i j hi hj hij u hu hui huj hr => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1' : N₁ ≤ n := (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)).trans hn
  have hn2' : N₂ ≤ n := (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)).trans hn
  have hmono : ∀ a c : ℝ, a ≤ c → sc a n ≤ sc c n := fun a c hac =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hac
  have hji : j ∉ D.grp i := by
    intro h
    apply hij
    have h' : j ∈ S3.group D.φ D.t₀ (D.γ 0) i := h
    have h'' := (Finset.mem_filter.1 h').2
    show i ∈ S3.group D.φ D.t₀ (D.γ 0) j
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h''.symm⟩
  have hNM := (rs_not_linked_parts D.φ D.t₀ n (rs_not_linked D i j hji)).2
  have hdist := rs_bar_dist D H hH hD hpad hu i j hui huj
  have hgi := rs_guard_nonsec (D.kind i) n hn1 hi
  have hgj := rs_guard_nonsec (D.kind j) n hn1 hj
  have hsH : 0 ≤ sc eH n := (rs_sc_pos _ n hn1).le
  have hprod_i : sc eH n * sc (eD EStar) n = sc (eH + eD EStar) n := rs_sc_mul _ _ n hn1
  have hgi' : 2 * sc eH n * S3.guard n (D.kind i) ≤ 8 * sc (eH + eD EStar) n := by
    have := mul_le_mul_of_nonneg_left hgi (by linarith : (0 : ℝ) ≤ 2 * sc eH n)
    linarith
  have hgj' : 2 * sc eH n * S3.guard n (D.kind j) ≤ 8 * sc (eH + eD EStar) n := by
    have := mul_le_mul_of_nonneg_left hgj (by linarith : (0 : ℝ) ≤ 2 * sc eH n)
    linarith
  have hpow := h1 n hn1'
  have hd : ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 10 * sc (eB EStar) n := by
    have hr' : ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n := hr
    have := hmono eb (eB EStar) hE
    linarith
  have key := rs_speed_of_not_meet D hD hpad hC hu i j hNM hd
  have hu2 : u ≤ 2 * sc eH n := hu.2.trans hD.range.2
  have hcu : Cf * u ≤ Cf * (2 * sc eH n) := mul_le_mul_of_nonneg_left hu2 hC.C_pos.le
  have hbig := h2 n hn2'
  rw [max_eq_left hC.C_pos.le] at hbig
  linarith

end ChaosF.Proofs
