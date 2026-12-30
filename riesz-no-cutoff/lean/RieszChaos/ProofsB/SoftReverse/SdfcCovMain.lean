module

public import RieszChaos.ProofsB.SoftReverse.SdfcCov

/-! # C3 assembly: `sdfc_cov` (prefix `sdfc_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 400000 in
/-- Pure-real core of C3: the pairing error at `(s, v)`, `0 ≤ s ≤ v ≤ 1`, is `≤ ε(1 + s r²)`
where `r = √ℓ`, `q = √s`. -/
lemma sdfc_cov_scalar {ε Cc Cx K w Kq c P Q a b β4 s v q r : ℝ}
    (hε : 0 < ε) (hCc : 0 ≤ Cc) (hCx : 0 ≤ Cx) (hK : 0 ≤ K) (hw : 0 ≤ w) (hKq : 0 ≤ Kq)
    (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hsv : s ≤ v) (hv1 : v ≤ 1) (hq : 0 ≤ q) (hq2 : q ^ 2 = s)
    (hr : 1 ≤ r) (hwc : w * (Cx * c) ≤ 2 * ε / 5)
    (hR : 5 * (Cc ^ 2 + Cx * K + Cc * c + 3 * Kq) ≤ 2 * ε * r)
    (hE : |P - Q| ≤ Cc * s ^ 2 * (Cc * v ^ 2) + Cx * (K * s * v ^ 2 + w * v ^ 2 * a)
      + Cc * s ^ 2 * b)
    (hQ : |Q - β4| ≤ 3 * Kq * q)
    (ha0 : 0 ≤ a) (ha : a ≤ c * q * r) (hb0 : 0 ≤ b) (hb : b ≤ c * r) :
    |P - β4| ≤ ε * (1 + s * r ^ 2) := by
  have hr0 : 0 ≤ r := by linarith
  have hu : 0 < r := by linarith
  have hs1 : s ≤ 1 := hsv.trans hv1
  have hZ : 0 ≤ 1 + s * r ^ 2 := by positivity
  have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hv1
  have hqr0 : 0 ≤ q * r := mul_nonneg hq hr0
  have hm : (q * r) ^ 2 = s * r ^ 2 := by rw [mul_pow, hq2]
  have hm2 : 2 * (q * r) ≤ 1 + s * r ^ 2 := by nlinarith [sq_nonneg (q * r - 1)]
  have hsr : s * r ≤ s * r ^ 2 := by nlinarith
  have hs2r : s ^ 2 * r ≤ s * r ^ 2 := by nlinarith
  have hs2r2 : s ^ 2 * r ^ 2 ≤ s * r ^ 2 := by nlinarith
  set Z := 1 + s * r ^ 2 with hZdef
  set u := Z / r with hudef
  have hu0 : 0 ≤ u := div_nonneg hZ hr0
  have F1 : s ^ 2 ≤ u := by rw [hudef, le_div_iff₀ hu]; nlinarith
  have F2 : s ≤ u := by rw [hudef, le_div_iff₀ hu]; nlinarith
  have F3 : s ^ 2 * r ≤ u := by rw [hudef, le_div_iff₀ hu]; nlinarith
  have F4 : q ≤ u := by rw [hudef, le_div_iff₀ hu]; nlinarith
  have T1 : Cc * s ^ 2 * (Cc * v ^ 2) ≤ Cc ^ 2 * u := by
    have h1 : s ^ 2 * v ^ 2 ≤ u := by nlinarith [sq_nonneg s]
    calc Cc * s ^ 2 * (Cc * v ^ 2) = Cc ^ 2 * (s ^ 2 * v ^ 2) := by ring
      _ ≤ Cc ^ 2 * u := mul_le_mul_of_nonneg_left h1 (sq_nonneg Cc)
  have T2 : Cx * (K * s * v ^ 2 + w * v ^ 2 * a) ≤ Cx * K * u + Cx * (w * (c * (Z / 2))) := by
    have hKs : K * s * v ^ 2 ≤ K * u := by
      have h1 : s * v ^ 2 ≤ u := by nlinarith [sq_nonneg v]
      calc K * s * v ^ 2 = K * (s * v ^ 2) := by ring
        _ ≤ K * u := mul_le_mul_of_nonneg_left h1 hK
    have hcqr : c * q * r ≤ c * (Z / 2) := by
      have e : c * q * r = c * (q * r) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc
    have hwa : w * v ^ 2 * a ≤ w * (c * (Z / 2)) := by
      calc w * v ^ 2 * a = w * (v ^ 2 * a) := by ring
        _ ≤ w * (c * q * r) := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left ha0 hv2).trans ha) hw
        _ ≤ w * (c * (Z / 2)) := mul_le_mul_of_nonneg_left hcqr hw
    have : Cx * (K * s * v ^ 2 + w * v ^ 2 * a) ≤ Cx * (K * u + w * (c * (Z / 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hKs hwa) hCx
    calc _ ≤ Cx * (K * u + w * (c * (Z / 2))) := this
      _ = Cx * K * u + Cx * (w * (c * (Z / 2))) := by ring
  have T3 : Cc * s ^ 2 * b ≤ Cc * c * u := by
    have hb' : s ^ 2 * b ≤ s ^ 2 * (c * r) := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
    calc Cc * s ^ 2 * b = Cc * (s ^ 2 * b) := by ring
      _ ≤ Cc * (s ^ 2 * (c * r)) := mul_le_mul_of_nonneg_left hb' hCc
      _ = Cc * c * (s ^ 2 * r) := by ring
      _ ≤ Cc * c * u := mul_le_mul_of_nonneg_left F3 (mul_nonneg hCc hc)
  have T4 : 3 * Kq * q ≤ 3 * Kq * u := mul_le_mul_of_nonneg_left F4 (by linarith)
  have hPQ := abs_sub_le P Q β4
  have hE2 : |P - Q| ≤ Cc ^ 2 * u + (Cx * K * u + Cx * (w * (c * (Z / 2)))) + Cc * c * u := by
    have := hE
    have e1 := T1
    have e2 := T2
    have e3 := T3
    linarith
  have hQ2 : |Q - β4| ≤ 3 * Kq * u := hQ.trans T4
  -- the main sum
  have hRu : (Cc ^ 2 + Cx * K + Cc * c + 3 * Kq) * u ≤ 2 * ε / 5 * Z := by
    rw [hudef, ← mul_div_assoc, div_le_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_right hR hZ]
  have hwZ : Cx * (w * (c * (Z / 2))) ≤ ε / 5 * Z := by
    have e : Cx * (w * (c * (Z / 2))) = (w * (Cx * c)) * (Z / 2) := by ring
    rw [e]
    have h2 : (w * (Cx * c)) * (Z / 2) ≤ (2 * ε / 5) * (Z / 2) :=
      mul_le_mul_of_nonneg_right hwc (by positivity)
    linarith
  have hfin : (Cc ^ 2 + Cx * K + Cc * c + 3 * Kq) * u + Cx * (w * (c * (Z / 2)))
      ≤ ε * Z := by
    have : (Cc ^ 2 + Cx * K + Cc * c + 3 * Kq) * u = Cc ^ 2 * u + Cx * K * u + Cc * c * u
        + 3 * Kq * u := by ring
    nlinarith [mul_nonneg hε.le hZ]
  linarith [hE2, hQ2, hfin, hRu, hwZ, mul_nonneg hε.le hZ]


/-- The kernel bridge for `A`: the two-time pairing is the kernel integral `∫ A_s A_v`. -/
lemma sdfc_inner_A {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W) {s v : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hv0 : 0 ≤ v) (hvT : v ≤ T) {ι : Type}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    hsInner b (famA (fun r => ops.U r 0) s) (famA (fun r => ops.U r 0) v) =
      ∫ p, sdfcAk ops s p.1 p.2 * sdfcAk ops v p.1 p.2 ∂(μ.prod μ) := by
  obtain ⟨hrepS, hHSs⟩ := sdfc_famA_rep ops hs0 hsT
  obtain ⟨hrepV, hHSv⟩ := sdfc_famA_rep ops hv0 hvT
  exact krn_hsInner_eq (K₁ := sdfcAk ops s) (K₂ := sdfcAk ops v)
    (sdfc_A_mem ops hs0 hsT) (sdfc_A_mem ops hv0 hvT) hrepS hrepV b hHSs hHSv

/-- The kernel bridge for `J`: the two-time pairing is the kernel integral `∫ F_s F_v`. -/
lemma sdfc_inner_J {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W)
    (hcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => W q.1 q.2.1 q.2.2)
      (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))))
    {B : ℝ} (hB : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, |W s z z'| ≤ B)
    {s v : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (hv0 : 0 ≤ v) (hvT : v ≤ T) {ι : Type}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    hsInner b (famJ ops.Tt s) (famJ ops.Tt v) =
      ∫ p, sdfcF W s p * sdfcF W v p ∂(μ.prod μ) := by
  obtain ⟨hrepS, hmemS, hHSs⟩ := sdfc_famJ_rep ops hcont hB hs0 hsT
  obtain ⟨hrepV, hmemV, hHSv⟩ := sdfc_famJ_rep ops hcont hB hv0 hvT
  exact krn_hsInner_eq (K₁ := fun z z' => sdfcF W s (z, z')) (K₂ := fun z z' => sdfcF W v (z, z'))
    hmemS hmemV hrepS hrepV b hHSs hHSv

set_option maxHeartbeats 400000 in
/-- **C3.** Covariance of `A`: `|∫ A_t A_u − 4ℓβ(min t u)| ≤ ε(1 + min·ℓ)` eventually in `N`. -/
theorem sdfc_cov {C₁ T : ℝ} {μ : Measure Phase} {N₀ : ℕ} {d ℓ : ℕ → ℝ}
    {W : ℕ → ℝ → Phase → Phase → ℝ} {β : ℝ → ℝ} {Cβ C₂ K : ℝ}
    {O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)}
    (h : SdfcHyp C₁ T μ N₀ d ℓ W β Cβ C₂ K O) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      ∀ u ∈ softTimeInterval T,
      |∫ p, sdfcAk (O N hN) t p.1 p.2 * sdfcAk (O N hN) u p.1 p.2 ∂(μ.prod μ)
          - 4 * ℓ N * β (min t u)| ≤ ε * (1 + min t u * ℓ N) := by
  intro ε hε
  haveI := h.prob
  obtain ⟨M, hM1, C₄, hC₄, hfam⟩ := h.fam
  obtain ⟨Cc, hCc0, hcov⟩ := lead_cov_remainder (H := Lp ℝ 2 μ) M
  obtain ⟨Cx, hCx0, hcross⟩ := sdfc_cross (H := Lp ℝ 2 μ) M
  have hT1 : T ≤ 1 := h.T_le
  have hTpos : 0 ≤ T := h.T_pos.le
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.sqrt (2 * |C₂|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; exact Real.sqrt_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * ε / (5 * (Cx * c + 1)) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hX]
    have : 0 ≤ Cx * c := mul_nonneg hCx0 hc0
    apply div_pos (by linarith)
    linarith
  have hXe : X * (Cx * c + 1) = 2 * ε / 5 := by
    rw [hX]
    have : 0 < Cx * c + 1 := by have := mul_nonneg hCx0 hc0; linarith
    field_simp
  have hwc_of : ∀ w : ℝ, 0 ≤ w → w ≤ X → w * (Cx * c) ≤ 2 * ε / 5 := by
    intro w hw hwX
    have hnn : 0 ≤ Cx * c := mul_nonneg hCx0 hc0
    have h1 : w * (Cx * c) ≤ X * (Cx * c) := mul_le_mul_of_nonneg_right hwX hnn
    have h2 : X * (Cx * c) = 2 * ε / 5 - X := by linarith [hXe]
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min 1 (X / (C₄ + 1)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]; exact lt_min one_pos (div_pos hXpos (by linarith))
  have hy1 : y ≤ 1 := by rw [hy]; exact min_le_left _ _
  have hyX : C₄ * y ≤ X := by
    have h1 : y ≤ X / (C₄ + 1) := by rw [hy]; exact min_le_right _ _
    have h2 : y * (C₄ + 1) ≤ X := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  have hδ0 : 0 < y ^ 4 := pow_pos hy0 4
  have hδ1 : y ^ 4 ≤ 1 := pow_le_one₀ hy0.le hy1
  obtain ⟨K', hK'0, N₁, hfamN⟩ := hfam (y ^ 4) hδ0 hδ1
  have hδr : (y ^ 4) ^ ((1 : ℝ) / 4) = y := sdfc_rpow4 hy0.le
  have hwX : ∀ N (hN : N₀ ≤ N), N₁ ≤ N → ∃ w : ℝ, 0 ≤ w ∧ w ≤ X ∧
      LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K' w := by
    intro N hN hNN
    obtain ⟨w, hw0, hwle, hLF⟩ := hfamN N hN hNN
    rw [hδr] at hwle
    exact ⟨w, hw0, by linarith, hLF⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Cc ^ 2 + Cx * K' + Cc * c + 3 * |K| := ⟨_, rfl⟩
  have hR0 : 0 ≤ 5 * R / (2 * ε) := by
    rw [hRdef]
    have : 0 ≤ Cc ^ 2 + Cx * K' + Cc * c + 3 * |K| := by
      have := mul_nonneg hCx0 hK'0; have := mul_nonneg hCc0 hc0
      nlinarith [sq_nonneg Cc, abs_nonneg K]
    apply div_nonneg (by linarith) (by linarith)
  have hℓev : ∀ᶠ N in atTop, 1 + (5 * R / (2 * ε)) ^ 2 ≤ ℓ N :=
    h.ℓ_top.eventually_ge_atTop _
  have hNev : ∀ᶠ N in atTop, N₀ ≤ N ∧ N₁ ≤ N :=
    (eventually_ge_atTop N₀).and (eventually_ge_atTop N₁)
  filter_upwards [hℓev, hNev] with N hℓN hNN
  intro hN
  have hℓ1 : 1 ≤ ℓ N := by linarith [sq_nonneg (5 * R / (2 * ε))]
  have hℓ0 : 0 ≤ ℓ N := by linarith
  have hr1 : 1 ≤ Real.sqrt (ℓ N) := by
    have := Real.sqrt_le_sqrt hℓ1
    rwa [Real.sqrt_one] at this
  have hr2 : Real.sqrt (ℓ N) ^ 2 = ℓ N := Real.sq_sqrt hℓ0
  have hr5 : 5 * R ≤ 2 * ε * Real.sqrt (ℓ N) := by
    have h1 : |5 * R / (2 * ε)| ≤ Real.sqrt (ℓ N) :=
      Real.abs_le_sqrt (by linarith [hℓN])
    have h2 : 5 * R / (2 * ε) ≤ Real.sqrt (ℓ N) := (le_abs_self _).trans h1
    rw [div_le_iff₀ (by linarith)] at h2
    have e : 2 * ε * Real.sqrt (ℓ N) = Real.sqrt (ℓ N) * (2 * ε) := by ring
    linarith
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  obtain ⟨w, hw0, hwX', hLF⟩ := hwX N hN (hNN.2)
  have hwc := hwc_of w hw0 hwX'
  obtain ⟨BN, hBN⟩ := h.W_bdd N hN
  have hβ0 : β 0 = 0 := by
    have h1 := h.β_le 0 ⟨le_rfl, hTpos⟩
    have h2 := h.β_nonneg 0 ⟨le_rfl, hTpos⟩
    simp only [mul_zero] at h1
    exact le_antisymm h1 h2
  have key : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ T →
      |∫ p, sdfcAk (O N hN) s p.1 p.2 * sdfcAk (O N hN) v p.1 p.2 ∂(μ.prod μ)
          - 4 * ℓ N * β s| ≤ ε * (1 + s * ℓ N) := by
    intro s v hs0 hsv hvT
    have hsT : s ≤ T := hsv.trans hvT
    have hs1 : s ≤ 1 := hsT.trans hT1
    have hv1 : v ≤ 1 := hvT.trans hT1
    have hsmem : s ∈ softTimeInterval T := ⟨hs0, hsT⟩
    have hvmem : v ∈ softTimeInterval T := ⟨hs0.trans hsv, hvT⟩
    obtain ⟨hJs, hJsq⟩ := sdfc_hsJ_sq (O N hN) (h.W_cont N hN) hBN hs0 hsT
    obtain ⟨hJv, hJvsq⟩ := sdfc_hsJ_sq (O N hN) (h.W_cont N hN) hBN (hs0.trans hsv) hvT
    obtain ⟨-, hAs⟩ := sdfc_famA_rep (O N hN) hs0 hsT
    obtain ⟨-, hAv⟩ := sdfc_famA_rep (O N hN) (hs0.trans hsv) hvT
    have hcs : ∀ hE : IsHilbertSchmidt (famA (fun r => (O N hN).U r 0) s + famJ (O N hN).Tt s),
        hsNorm _ hE ≤ Cc * s ^ 2 := by
      obtain ⟨hE, hle⟩ := (hcov (O N hN).Tt (fun r => (O N hN).U r 0) T K' w hLF s
        ⟨hs0, hsT⟩).1
      intro hE'
      exact hle
    have hcv : ∀ hE : IsHilbertSchmidt (famA (fun r => (O N hN).U r 0) v + famJ (O N hN).Tt v),
        hsNorm _ hE ≤ Cc * v ^ 2 := by
      obtain ⟨hE, hle⟩ := (hcov (O N hN).Tt (fun r => (O N hN).U r 0) T K' w hLF v
        ⟨hs0.trans hsv, hvT⟩).1
      intro hE'
      exact hle
    have hCxs := hcross (O N hN).Tt (fun r => (O N hN).U r 0) T K' w hLF s v hs0 hsv hvT
      b hJs
    have hPair := sdfc_pair_op b hLF hs0 hsv hvT hJs hJv hAs hAv hcs hcv hCxs
    rw [sdfc_inner_A (O N hN) hs0 hsT (hs0.trans hsv) hvT b,
      sdfc_inner_J (O N hN) (h.W_cont N hN) hBN hs0 hsT (hs0.trans hsv) hvT b] at hPair
    have hQ : |∫ p, sdfcF (W N) s p * sdfcF (W N) v p ∂(μ.prod μ) - 4 * ℓ N * β s|
        ≤ 3 * |K| * Real.sqrt s := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · subst h0
        have hF0 : ∀ p, sdfcF (W N) 0 p = 0 := fun p => by simp [sdfcF]
        simp [hF0, hβ0]
      · have hJm := h.J_mass N hN s v hpos hsv hvT
        have hl := sdfc_tlog hpos hs1
        have hnn : 0 ≤ s * (1 + |Real.log s|) := by positivity
        calc _ ≤ K * s * (1 + |Real.log s|) := hJm
          _ ≤ |K| * (s * (1 + |Real.log s|)) := by
              have e : K * s * (1 + |Real.log s|) = K * (s * (1 + |Real.log s|)) := by ring
              rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hnn
          _ ≤ |K| * (3 * Real.sqrt s) := mul_le_mul_of_nonneg_left hl (abs_nonneg K)
          _ = 3 * |K| * Real.sqrt s := by ring
    have hasq : hsNorm (famJ (O N hN).Tt s) hJs ^ 2 ≤ 2 * |C₂| * s * ℓ N := by
      rw [hJsq]
      have hJ := h.J_sq N hN s hsmem
      have hab : 0 ≤ |C₂| * s := mul_nonneg (abs_nonneg _) hs0
      calc _ ≤ C₂ * s * (1 + ℓ N) := hJ
        _ ≤ |C₂| * s * (1 + ℓ N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hs0) (by linarith)
        _ ≤ 2 * |C₂| * s * ℓ N := by nlinarith [mul_nonneg hab (sub_nonneg.2 hℓ1)]
    have ha0 : 0 ≤ hsNorm (famJ (O N hN).Tt s) hJs := hsNorm_nonneg _ _
    have ha : hsNorm (famJ (O N hN).Tt s) hJs ≤ c * Real.sqrt s * Real.sqrt (ℓ N) := by
      rw [hcdef]; exact sdfc_sqrt_bound ha0 (by positivity) hs0 hℓ0 hasq
    have hb0 : 0 ≤ hsNorm (famJ (O N hN).Tt v) hJv := hsNorm_nonneg _ _
    have hbsq : hsNorm (famJ (O N hN).Tt v) hJv ^ 2 ≤ 2 * |C₂| * 1 * ℓ N := by
      rw [hJvsq]
      have hJ := h.J_sq N hN v hvmem
      have h1 : C₂ * v ≤ |C₂| * 1 :=
        le_trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (hs0.trans hsv))
          (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
      calc _ ≤ C₂ * v * (1 + ℓ N) := hJ
        _ ≤ |C₂| * 1 * (1 + ℓ N) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ 2 * |C₂| * 1 * ℓ N := by nlinarith [mul_nonneg (abs_nonneg C₂) (sub_nonneg.2 hℓ1)]
    have hb : hsNorm (famJ (O N hN).Tt v) hJv ≤ c * Real.sqrt (ℓ N) := by
      have := sdfc_sqrt_bound hb0 (by positivity) zero_le_one hℓ0 hbsq
      rw [Real.sqrt_one, mul_one, ← hcdef] at this
      exact this
    have hR' : 5 * (Cc ^ 2 + Cx * K' + Cc * c + 3 * |K|) ≤ 2 * ε * Real.sqrt (ℓ N) := by
      rw [← hRdef]; exact hr5
    have hsc := sdfc_cov_scalar hε hCc0 hCx0 hK'0 hw0 (abs_nonneg K) hc0 hs0 hsv hv1
      (Real.sqrt_nonneg s) (Real.sq_sqrt hs0) hr1 hwc hR' hPair hQ ha0 ha hb0 hb
    rw [hr2] at hsc
    exact hsc
  intro t ht u hu
  rcases le_total t u with htu | hut
  · rw [min_eq_left htu]
    exact key t u ht.1 htu hu.2
  · rw [min_eq_right hut]
    have e : ∫ p, sdfcAk (O N hN) t p.1 p.2 * sdfcAk (O N hN) u p.1 p.2 ∂(μ.prod μ) =
        ∫ p, sdfcAk (O N hN) u p.1 p.2 * sdfcAk (O N hN) t p.1 p.2 ∂(μ.prod μ) := by
      congr 1; funext p; ring
    rw [e]
    exact key u t hu.1 hut ht.2

end RieszChaos.ProofsB
