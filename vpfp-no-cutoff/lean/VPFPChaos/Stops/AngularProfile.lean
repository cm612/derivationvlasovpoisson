module

public import VPFPChaos.Stops.AngularDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The profile of the incoming test function (`VPFP-rev1.tex` L627-637)

With `γ = 1/8`, `S(r,s) = r^γ h0(s/r^γ)`, `B(a,r) = √(4a/r + r^{2γ})`, `Θ = d² + 8σr³/(3S)`,
`F = (d²/Θ) e^{-q/Θ}` (with `q = ℓ²`), and `Φ = χ(r) η(s/B) F`. Here `s = -⟪z,u⟫/‖z‖`
and `q = ‖z‖²‖u‖² - ⟪z,u⟫²`. This file: definitions, smoothness, the range `0 ≤ Φ ≤ 1`,
the support, and the lower bound at the first approach.
-/

@[expose] public section

namespace VPFPChaos

open Real CoulombCutoff

/-- The exponent `γ = 1/8` of the paper. -/
noncomputable def angGamma : ℝ := 1 / 8

/-- The smooth positive function `h0 t = 1 + φ(t-1)(t-1)` with `φ` the smooth transition:
it equals `1` on `(-∞,1]`, `t` on `[2,∞)`, and is at least `1` on `ℝ`. -/
noncomputable def angH0 (t : ℝ) : ℝ :=
  1 + Real.smoothTransition (t - 1) * (t - 1)

/-- `S(r,s) = r^γ h0(s/r^γ)`. -/
noncomputable def angS (r s : ℝ) : ℝ :=
  r ^ angGamma * angH0 (s / r ^ angGamma)

/-- `B(a,r) = √(4a/r + r^{2γ})`. -/
noncomputable def angB (a r : ℝ) : ℝ :=
  Real.sqrt (4 * a / r + r ^ (2 * angGamma))

/-- `Θ(r,s) = d² + 8σr³/(3S(r,s))`. -/
noncomputable def angTheta (d σ r s : ℝ) : ℝ :=
  d ^ 2 + 8 * σ * r ^ 3 / (3 * angS r s)

/-- `F(r,s,q) = (d²/Θ) e^{-q/Θ}`. -/
noncomputable def angF (d σ r s q : ℝ) : ℝ :=
  d ^ 2 / angTheta d σ r s * Real.exp (-q / angTheta d σ r s)

/-- The radial cut-off `χ(r) = 1 - S((2r - r0)/r0)`: one for `r ≤ r0/2`, zero for `r ≥ r0`. -/
noncomputable def angChi (r0 r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((2 * r - r0) / r0)

/-- The incoming cut-off `η(t) = S(t+2)`: zero for `t ≤ -2`, one for `t ≥ -1`. -/
noncomputable def angEta (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2)

/-- The radial profile `Ψ(r,s,q) = χ(r) η(s/B) F(r,s,q)`. -/
noncomputable def angPsi (a d σ r0 r s q : ℝ) : ℝ :=
  angChi r0 r * angEta (s / angB a r) * angF d σ r s q

/-- The test function `Φ(z,u) = Ψ(‖z‖, s(z,u), q(z,u))` with `s = -⟪z,u⟫/‖z‖`,
`q = ‖z‖²‖u‖² - ⟪z,u⟫²`. -/
noncomputable def angPhi (a d σ r0 : ℝ) (z u : Pos) : ℝ :=
  angPsi a d σ r0 ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)

section Elementary

lemma angH0_eq_one {t : ℝ} (h : t ≤ 1) : angH0 t = 1 := by
  unfold angH0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

lemma angH0_eq_self {t : ℝ} (h : 2 ≤ t) : angH0 t = t := by
  unfold angH0
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma one_le_angH0 (t : ℝ) : 1 ≤ angH0 t := by
  unfold angH0
  rcases le_total t 1 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have h1 := Real.smoothTransition.nonneg (t - 1)
    have h2 : 0 ≤ t - 1 := by linarith
    nlinarith [mul_nonneg h1 h2]

lemma angS_pos {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 < angS r s := by
  unfold angS
  have : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  exact mul_pos this (lt_of_lt_of_le one_pos (one_le_angH0 _))

lemma one_le_angS {r : ℝ} (hr : 0 < r) (s : ℝ) : r ^ angGamma ≤ angS r s := by
  unfold angS
  have : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  nlinarith [one_le_angH0 (s / r ^ angGamma)]

lemma angS_eq_self {r s : ℝ} (hr : 0 < r) (hs : 2 * r ^ angGamma ≤ s) : angS r s = s := by
  unfold angS
  have hpos : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  rw [angH0_eq_self, mul_div_cancel₀ _ hpos.ne']
  rw [le_div_iff₀ hpos]
  linarith

lemma angTheta_ge {d σ r s : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) : d ^ 2 ≤ angTheta d σ r s := by
  unfold angTheta
  have hS := angS_pos hr s
  have : 0 ≤ 8 * σ * r ^ 3 / (3 * angS r s) := by positivity
  linarith

lemma angTheta_pos {d σ r s : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    0 < angTheta d σ r s :=
  lt_of_lt_of_le (by positivity) (angTheta_ge hr hσ)

lemma angF_nonneg {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    0 ≤ angF d σ r s q := by
  unfold angF
  have hΘ := angTheta_pos hr hσ hd (s := s)
  positivity

lemma angF_le_one {d σ r s q : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) (hq : 0 ≤ q) :
    angF d σ r s q ≤ 1 := by
  unfold angF
  have hΘ := angTheta_pos hr hσ hd (s := s)
  have hge := angTheta_ge (d := d) (σ := σ) (s := s) hr hσ
  have h1 : d ^ 2 / angTheta d σ r s ≤ 1 := by
    rw [div_le_one hΘ]; exact hge
  have h2 : Real.exp (-q / angTheta d σ r s) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ q / angTheta d σ r s := div_nonneg hq hΘ.le
    rw [neg_div]; linarith
  have h0 : 0 ≤ d ^ 2 / angTheta d σ r s := div_nonneg (sq_nonneg d) hΘ.le
  calc d ^ 2 / angTheta d σ r s * Real.exp (-q / angTheta d σ r s)
      ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

lemma angChi_eq_one {r0 r : ℝ} (hr0 : 0 < r0) (h : r ≤ r0 / 2) : angChi r0 r = 1 := by
  unfold angChi
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · apply div_nonpos_of_nonpos_of_nonneg _ hr0.le
    linarith

lemma angChi_eq_zero {r0 r : ℝ} (hr0 : 0 < r0) (h : r0 ≤ r) : angChi r0 r = 0 := by
  unfold angChi
  have : 1 ≤ (2 * r - r0) / r0 := by
    rw [le_div_iff₀ hr0]; linarith
  rw [Real.smoothTransition.one_of_one_le this]; ring

lemma angChi_mem {r0 r : ℝ} : 0 ≤ angChi r0 r ∧ angChi r0 r ≤ 1 := by
  unfold angChi
  constructor
  · linarith [Real.smoothTransition.le_one ((2 * r - r0) / r0)]
  · linarith [Real.smoothTransition.nonneg ((2 * r - r0) / r0)]

lemma angEta_mem (t : ℝ) : 0 ≤ angEta t ∧ angEta t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma angEta_eq_one {t : ℝ} (h : -1 ≤ t) : angEta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end Elementary

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}

lemma contDiff_angH0 : ContDiff ℝ n angH0 := by
  unfold angH0
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

lemma cda_angS {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hpos : 0 < f x) : ContDiffAt ℝ n (fun y => angS (f y) (g y)) x := by
  unfold angS
  have h1 : ContDiffAt ℝ n (fun y => f y ^ angGamma) x := hf.rpow_const_of_ne hpos.ne'
  have hp : f x ^ angGamma ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have h2 : ContDiffAt ℝ n (fun y => g y / f y ^ angGamma) x := hg.div h1 hp
  exact h1.mul (contDiff_angH0.contDiffAt.comp x h2)

lemma cda_angB {a : ℝ} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hpos : 0 < f x)
    (ha : 0 < a) : ContDiffAt ℝ n (fun y => angB a (f y)) x := by
  unfold angB
  have h1 : ContDiffAt ℝ n (fun y => f y ^ (2 * angGamma)) x := hf.rpow_const_of_ne hpos.ne'
  have h0 : ContDiffAt ℝ n (fun y => 4 * a / f y) x := contDiffAt_const.div hf hpos.ne'
  have h2 : ContDiffAt ℝ n (fun y => 4 * a / f y + f y ^ (2 * angGamma)) x := h0.add h1
  refine h2.sqrt ?_
  have : 0 < 4 * a / f x + f x ^ (2 * angGamma) := by
    have := Real.rpow_pos_of_pos hpos (2 * angGamma)
    positivity
  exact this.ne'

lemma cda_angTheta {d σ : ℝ} {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hpos : 0 < f x) :
    ContDiffAt ℝ n (fun y => angTheta d σ (f y) (g y)) x := by
  unfold angTheta
  have hSd := cda_angS hf hg hpos
  have hS : 0 < angS (f x) (g x) := angS_pos hpos (g x)
  have h3 : ContDiffAt ℝ n (fun y => 3 * angS (f y) (g y)) x := contDiffAt_const.mul hSd
  have hnum : ContDiffAt ℝ n (fun y => 8 * σ * f y ^ 3) x :=
    (contDiffAt_const.mul (hf.pow 3))
  exact contDiffAt_const.add (hnum.div h3 (by positivity))

lemma cda_angF {d σ : ℝ} {f g h : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x) (hpos : 0 < f x) (hσ : 0 < σ) (hd : d ≠ 0) :
    ContDiffAt ℝ n (fun y => angF d σ (f y) (g y) (h y)) x := by
  unfold angF
  have hΘ : ContDiffAt ℝ n (fun y => angTheta d σ (f y) (g y)) x :=
    cda_angTheta hf hg hpos
  have hΘpos : 0 < angTheta d σ (f x) (g x) := angTheta_pos hpos hσ.le hd
  have hΘne : angTheta d σ (f x) (g x) ≠ 0 := hΘpos.ne'
  have h1 : ContDiffAt ℝ n (fun y => d ^ 2 / angTheta d σ (f y) (g y)) x :=
    contDiffAt_const.div hΘ hΘne
  have h2 : ContDiffAt ℝ n (fun y => -h y / angTheta d σ (f y) (g y)) x :=
    (hh.neg).div hΘ hΘne
  exact h1.mul (Real.contDiff_exp.contDiffAt.comp x h2)

lemma cda_angChi {r0 : ℝ} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hr0 : r0 ≠ 0) :
    ContDiffAt ℝ n (fun y => angChi r0 (f y)) x := by
  unfold angChi
  have h1 : ContDiffAt ℝ n (fun y => (2 * f y - r0) / r0) x :=
    ((contDiffAt_const.mul hf).sub contDiffAt_const).div contDiffAt_const hr0
  exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp x h1)

lemma cda_angEta {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => angEta (f y)) x := by
  unfold angEta
  exact Real.smoothTransition.contDiff.contDiffAt.comp x (hf.add contDiffAt_const)

lemma cda_angPsi {a d σ r0 : ℝ} {f g h : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x) (hpos : 0 < f x) (ha : 0 < a)
    (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0) :
    ContDiffAt ℝ n (fun y => angPsi a d σ r0 (f y) (g y) (h y)) x := by
  unfold angPsi
  have hB : ContDiffAt ℝ n (fun y => angB a (f y)) x := cda_angB hf hpos ha
  have hBpos : 0 < angB a (f x) := by
    unfold angB
    apply Real.sqrt_pos.mpr
    have := Real.rpow_pos_of_pos hpos (2 * angGamma)
    positivity
  have hE : ContDiffAt ℝ n (fun y => angEta (g y / angB a (f y))) x :=
    cda_angEta (hg.div hB hBpos.ne')
  exact ((cda_angChi hf hr0).mul hE).mul (cda_angF hf hg hh hpos hσ hd)

end Smooth

section Global

/-- The quantity `q = ‖z‖²‖u‖² - ⟪z,u⟫²` is nonnegative (Cauchy-Schwarz). -/
lemma angQ_nonneg (z u : Pos) : 0 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2 := by
  have h := abs_real_inner_le_norm z u
  have h2 : (inner ℝ z u) ^ 2 ≤ (‖z‖ * ‖u‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [h2]

lemma angPsi_mem {a d σ r0 r s q : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (hr : 0 < r) (hq : 0 ≤ q) :
    0 ≤ angPsi a d σ r0 r s q ∧ angPsi a d σ r0 r s q ≤ 1 := by
  unfold angPsi
  have hc := angChi_mem (r0 := r0) (r := r)
  have he := angEta_mem (s / angB a r)
  have hF0 := angF_nonneg (s := s) hr hσ hd (d := d) (σ := σ) (q := q)
  have hF1 := angF_le_one (s := s) hr hσ hd hq (d := d) (σ := σ)
  constructor
  · exact mul_nonneg (mul_nonneg hc.1 he.1) hF0
  · have h1 : angChi r0 r * angEta (s / angB a r) ≤ 1 :=
      (mul_le_mul hc.2 he.2 he.1 zero_le_one).trans_eq (one_mul 1)
    have h2 : angChi r0 r * angEta (s / angB a r) * angF d σ r s q ≤ 1 * 1 :=
      mul_le_mul h1 hF1 hF0 zero_le_one
    simpa using h2

lemma angPhi_mem {a d σ r0 : ℝ} (hσ : 0 ≤ σ) (hd : d ≠ 0) (z u : Pos) (hz : z ≠ 0) :
    0 ≤ angPhi a d σ r0 z u ∧ angPhi a d σ r0 z u ≤ 1 :=
  angPsi_mem hσ hd (norm_pos_iff.mpr hz) (angQ_nonneg z u)

lemma angPhi_eq_zero {a d σ r0 : ℝ} (hr0 : 0 < r0) (z u : Pos) (h : r0 ≤ ‖z‖) :
    angPhi a d σ r0 z u = 0 := by
  unfold angPhi angPsi
  rw [angChi_eq_zero hr0 h, zero_mul, zero_mul]

lemma angPhi_contDiffOn {a d σ r0 : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hd : d ≠ 0) (hr0 : r0 ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => angPhi a d σ r0 q.1 q.2) {q | q.1 ≠ 0} := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  have hq' : q.1 ≠ 0 := hq
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.1‖) q :=
    (contDiff_fst.contDiffAt).norm ℝ hq'
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => -inner ℝ y.1 y.2) q :=
    (contDiffAt_fst.inner ℝ contDiffAt_snd).neg
  have hn : 0 < ‖q.1‖ := norm_pos_iff.mpr hq'
  have hgn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => -inner ℝ y.1 y.2 / ‖y.1‖) q :=
    hg.div hf hn.ne'
  have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.1‖ ^ 2 * ‖y.2‖ ^ 2 - (inner ℝ y.1 y.2) ^ 2) q := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.1‖ ^ 2) q := hf.pow 2
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => ‖y.2‖ ^ 2) q :=
      (contDiff_norm_sq ℝ).contDiffAt.comp q contDiff_snd.contDiffAt
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Phase => (inner ℝ y.1 y.2) ^ 2) q :=
      (contDiffAt_fst.inner ℝ contDiffAt_snd).pow 2
    exact (h1.mul h2).sub h3
  unfold angPhi
  exact cda_angPsi hf hgn hh hn ha hσ hd hr0

end Global

section Lower

/-- Lower bound of the profile at the first approach: if `χ = η = 1` (that is `r ≤ r0/2`, `s ≥ 0`)
and `Θ ≤ 2d²` (the hypothesis `hθ`), then `Ψ ≥ e^{-4M²}/2` when `0 ≤ q ≤ 4M²d²`. -/
lemma angPsi_lower {a d σ r0 r s q M : ℝ} (hd : 0 < d) (hσ : 0 ≤ σ) (hr : 0 < r)
    (hrr : r ≤ r0 / 2) (hr0 : 0 < r0) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hqM : q ≤ 4 * M ^ 2 * d ^ 2) (hθ : 8 * σ * r ^ 3 / (3 * r ^ angGamma) ≤ d ^ 2) :
    Real.exp (-4 * M ^ 2) / 2 ≤ angPsi a d σ r0 r s q := by
  have hsB : 0 ≤ s / angB a r := div_nonneg hs (Real.sqrt_nonneg _)
  unfold angPsi
  rw [angChi_eq_one hr0 hrr, angEta_eq_one (t := s / angB a r) (by linarith), one_mul, one_mul]
  unfold angF
  have hΘ0 : 0 < angTheta d σ r s := angTheta_pos hr hσ hd.ne' (s := s)
  have hΘge : d ^ 2 ≤ angTheta d σ r s := angTheta_ge hr hσ (s := s)
  have hΘle : angTheta d σ r s ≤ 2 * d ^ 2 := by
    unfold angTheta
    have hS : r ^ angGamma ≤ angS r s := one_le_angS hr s
    have hrg : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
    have : 8 * σ * r ^ 3 / (3 * angS r s) ≤ 8 * σ * r ^ 3 / (3 * r ^ angGamma) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have h1 : 1 / 2 ≤ d ^ 2 / angTheta d σ r s := by
    rw [le_div_iff₀ hΘ0]; linarith
  have h2 : -4 * M ^ 2 ≤ -q / angTheta d σ r s := by
    rw [neg_div]
    have : q / angTheta d σ r s ≤ 4 * M ^ 2 := by
      rw [div_le_iff₀ hΘ0]; nlinarith [sq_nonneg M]
    linarith
  have h3 : Real.exp (-4 * M ^ 2) ≤ Real.exp (-q / angTheta d σ r s) := Real.exp_le_exp.mpr h2
  calc Real.exp (-4 * M ^ 2) / 2 = (1 / 2) * Real.exp (-4 * M ^ 2) := by ring
    _ ≤ (d ^ 2 / angTheta d σ r s) * Real.exp (-q / angTheta d σ r s) :=
        mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)

end Lower

end VPFPChaos
