module

public import RepulsiveChaos.Restart.Shell.Taylor.PrimLip

/-! Pointwise-in-lag pair estimate for the first-mark difference of the centred kernel (ST8). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

lemma prod_norm_le_add' (x : Phase) : ‖x‖ ≤ ‖x.1‖ + ‖x.2‖ := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

lemma min_one_add_le (x c : ℝ) (hc : 0 ≤ c) : min 1 (x + c) ≤ min 1 x + c := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 (x + c)]
  · rw [min_eq_right h]; linarith [min_le_right 1 (x + c)]

lemma min_two_le_two_min_one (y : ℝ) (hy : 0 ≤ y) : min 2 y ≤ 2 * min 1 y := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, min_eq_right (by linarith : y ≤ 2)]; linarith
  · rw [min_eq_left h]; linarith [min_le_left 2 y]

lemma min_one_ball_le (x y ball : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 1 ≤ ball) :
    min 1 (ball * x + y) ≤ ball * min 1 (x + y) := by
  rcases le_total (x + y) 1 with h | h
  · rw [min_eq_right h]
    have h1 := min_le_right 1 (ball * x + y)
    nlinarith [mul_nonneg (sub_nonneg.2 hb) hy, mul_nonneg (sub_nonneg.2 hb) hx]
  · rw [min_eq_left h]
    have h1 := min_le_left 1 (ball * x + y)
    nlinarith

/-- Pointwise pair-term estimate in the first mark, on the visit indicator (off it the pair term vanishes). -/
theorem pt_pair {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) {K : Pos → Pos} {Csh r M ball L E ρ n d : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ Csh / M ^ 2) (hKL : ∀ x y, ‖K x - K y‖ ≤ Csh * ‖x - y‖ / (r * M ^ 2))
    (hKs : ∀ x, 4 * r < ‖x‖ → K x = 0)
    (hC : 0 ≤ C) (hCsh : 0 ≤ Csh) (hn0 : 0 ≤ n) (hd0 : 0 ≤ d) (hr : 0 < r) (hM : 0 < M) (hL : 0 < L) (hball : 8 ≤ ball)
    (hE : 0 ≤ E) (hρ0 : 0 ≤ ρ) (hρ : (1 + E) * ρ ≤ 4) (hn : n ≤ ρ * (r / L)) (hdn : d ≤ n)
    (P P' Q B : Phase)
    (h1 : ‖P - P'‖ ≤ E * d) (h2 : ‖(P - P').1‖ ≤ (1 + E) * L * d)
    (h3 : ‖P - Q‖ ≤ E * n) (h4 : ‖P.1 - Q.1‖ ≤ (1 + E) * L * n)
    (h5 : ‖P' - Q‖ ≤ E * n) (h6 : ‖P'.1 - Q.1‖ ≤ (1 + E) * L * n) :
    ‖pairScore f K s P B - pairScore f K s P' B‖ ≤
      if ‖Q.1 - B.1‖ ≤ ball * r then
        C * Csh * (E + 2 * (1 + E) * E * ρ + 2 * (1 + E) * ball) * d / M ^ 2 *
          (1 + min 1 (r + ‖Q.2 - B.2‖) / (r / L))
      else 0 := by
  have hLn : (1 + E) * L * n ≤ (1 + E) * ρ * r := by
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ (1 + E) * L)
    have e : (1 + E) * L * (ρ * (r / L)) = (1 + E) * ρ * r := by field_simp
    linarith
  have hLn' : (1 + E) * L * n ≤ 4 * r := by
    have := mul_le_mul_of_nonneg_right hρ (le_of_lt hr)
    linarith
  have hball0 : 0 ≤ ball := by linarith
  by_cases hind : ‖Q.1 - B.1‖ ≤ ball * r
  · rw [if_pos hind]
    have hKL' : ∀ x y, ‖K x - K y‖ ≤ Csh / (r * M ^ 2) * ‖x - y‖ := by
      intro x y
      have := hKL x y
      rwa [show Csh / (r * M ^ 2) * ‖x - y‖ = Csh * ‖x - y‖ / (r * M ^ 2) by ring]
    have hpd := pair_diff_pointwise hf hs (K := K) (Mk := Csh / M ^ 2) (Lk := Csh / (r * M ^ 2))
      hKb hKL' P P' B
    have hPB : ‖P' - B‖ ≤ E * n + (ball * r + ‖Q.2 - B.2‖) := by
      have e1 : P' - B = (P' - Q) + (Q - B) := by abel
      have e2 : ‖Q - B‖ ≤ ‖Q.1 - B.1‖ + ‖Q.2 - B.2‖ := by
        have := prod_norm_le_add' (Q - B)
        simpa using this
      have e3 := norm_add_le (P' - Q) (Q - B)
      rw [← e1] at e3
      linarith
    have hmin : min 2 ‖P' - B‖ ≤ 2 * (ball * min 1 (r + ‖Q.2 - B.2‖) + E * n) := by
      have a1 := min_two_le_two_min_one ‖P' - B‖ (norm_nonneg _)
      have a4 := min_one_ball_le r ‖Q.2 - B.2‖ ball hr.le (norm_nonneg _) (by linarith)
      have a5 : min 1 ‖P' - B‖ ≤ min 1 (ball * r + ‖Q.2 - B.2‖ + E * n) :=
        min_le_min_left 1 (by linarith)
      have a6 := min_one_add_le (ball * r + ‖Q.2 - B.2‖) (E * n)
        (mul_nonneg hE hn0)
      have a7 : min 1 (ball * r + ‖Q.2 - B.2‖ + E * n) ≤ min 1 (ball * r + ‖Q.2 - B.2‖) + E * n :=
        a6
      linarith
    have hT1 : C * ‖P - P'‖ * (Csh / M ^ 2) ≤ C * Csh * E * d / M ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (div_nonneg hCsh (sq_nonneg M))
      calc C * ‖P - P'‖ * (Csh / M ^ 2) ≤ C * (E * d) * (Csh / M ^ 2) := this
        _ = C * Csh * E * d / M ^ 2 := by ring
    have h2' : ‖P.1 - P'.1‖ ≤ (1 + E) * L * d := by simpa using h2
    have hr2 : 0 ≤ r * M ^ 2 := mul_nonneg hr.le (sq_nonneg M)
    have hcoef : 0 ≤ Csh / (r * M ^ 2) := div_nonneg hCsh hr2
    have hm0 : 0 ≤ min 1 (r + ‖Q.2 - B.2‖) := le_min zero_le_one (add_nonneg hr.le (norm_nonneg _))
    have hX0 : 0 ≤ ball * min 1 (r + ‖Q.2 - B.2‖) + E * n :=
      add_nonneg (mul_nonneg hball0 hm0) (mul_nonneg hE hn0)
    have hT2 : C * min 2 ‖P' - B‖ * (Csh / (r * M ^ 2) * ‖P.1 - P'.1‖) ≤
        C * (2 * (ball * min 1 (r + ‖Q.2 - B.2‖) + E * n)) * (Csh / (r * M ^ 2) * ((1 + E) * L * d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmin hC)
        (mul_le_mul_of_nonneg_left h2' hcoef) (mul_nonneg hcoef (norm_nonneg _))
        (mul_nonneg hC (mul_nonneg (by norm_num) hX0))
    have hℓ : 0 < r / L := div_pos hr hL
    have hnℓ : n / (r / L) ≤ ρ := (div_le_iff₀ hℓ).2 hn
    have heq : C * (2 * (ball * min 1 (r + ‖Q.2 - B.2‖) + E * n)) * (Csh / (r * M ^ 2) * ((1 + E) * L * d))
        = C * Csh * d / M ^ 2 * (2 * (1 + E) * (ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + E * (n / (r / L)))) := by
      field_simp
    have hkey : 2 * (1 + E) * (ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + E * (n / (r / L))) ≤
        2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ := by
      have h21 : 0 ≤ 2 * (1 + E) * E := by
        have : 0 ≤ 1 + E := by linarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hnℓ h21]
    have hdd : 0 ≤ C * Csh * d / M ^ 2 := div_nonneg (mul_nonneg (mul_nonneg hC hCsh) hd0) (sq_nonneg M)
    have hT3 : C * (2 * (ball * min 1 (r + ‖Q.2 - B.2‖) + E * n)) * (Csh / (r * M ^ 2) * ((1 + E) * L * d)) ≤
        C * Csh * (2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ) * d / M ^ 2 := by
      rw [heq]
      calc C * Csh * d / M ^ 2 * (2 * (1 + E) * (ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + E * (n / (r / L))))
          ≤ C * Csh * d / M ^ 2 * (2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ) :=
            mul_le_mul_of_nonneg_left hkey hdd
        _ = C * Csh * (2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ) * d / M ^ 2 := by ring
    have hx0 : 0 ≤ min 1 (r + ‖Q.2 - B.2‖) / (r / L) := div_nonneg hm0 hℓ.le
    have h21 : 0 ≤ 2 * (1 + E) := by linarith
    have hA : 0 ≤ E + 2 * (1 + E) * E * ρ := by
      have := mul_nonneg (mul_nonneg h21 hE) hρ0
      linarith
    have hpos : 0 ≤ 2 * (1 + E) * ball + (E + 2 * (1 + E) * E * ρ) * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) :=
      add_nonneg (mul_nonneg h21 hball0) (mul_nonneg hA hx0)
    have hextra : 0 ≤ C * Csh * (2 * (1 + E) * ball + (E + 2 * (1 + E) * E * ρ) * (min 1 (r + ‖Q.2 - B.2‖) / (r / L))) * d / M ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hCsh) hpos) hd0) (sq_nonneg M)
    have hexp : C * Csh * (E + 2 * (1 + E) * E * ρ + 2 * (1 + E) * ball) * d / M ^ 2 *
        (1 + min 1 (r + ‖Q.2 - B.2‖) / (r / L)) =
        C * Csh * E * d / M ^ 2 +
          C * Csh * (2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ) * d / M ^ 2 +
          C * Csh * (2 * (1 + E) * ball + (E + 2 * (1 + E) * E * ρ) * (min 1 (r + ‖Q.2 - B.2‖) / (r / L))) * d / M ^ 2 := by
      ring
    calc ‖pairScore f K s P B - pairScore f K s P' B‖
        ≤ C * ‖P - P'‖ * (Csh / M ^ 2) + C * min 2 ‖P' - B‖ * (Csh / (r * M ^ 2) * ‖P.1 - P'.1‖) := hpd
      _ ≤ C * Csh * E * d / M ^ 2 +
            C * Csh * (2 * (1 + E) * ball * (min 1 (r + ‖Q.2 - B.2‖) / (r / L)) + 2 * (1 + E) * E * ρ) * d / M ^ 2 :=
          add_le_add hT1 (hT2.trans hT3)
      _ ≤ _ := by
          rw [hexp]
          exact le_add_of_nonneg_right hextra
  · rw [if_neg hind]
    have hind' := not_le.mp hind
    have hbr : 8 * r ≤ ball * r := mul_le_mul_of_nonneg_right hball hr.le
    have hd1 : 4 * r < ‖P.1 - B.1‖ := by
      have e1 : Q.1 - B.1 = (P.1 - B.1) - (P.1 - Q.1) := by abel
      have := norm_sub_le (P.1 - B.1) (P.1 - Q.1)
      rw [← e1] at this
      linarith
    have hd2 : 4 * r < ‖P'.1 - B.1‖ := by
      have e1 : Q.1 - B.1 = (P'.1 - B.1) - (P'.1 - Q.1) := by abel
      have := norm_sub_le (P'.1 - B.1) (P'.1 - Q.1)
      rw [← e1] at this
      linarith
    have hK0 : K (P.1 - B.1) = 0 := hKs _ hd1
    have hK1 : K (P'.1 - B.1) = 0 := hKs _ hd2
    unfold pairScore
    rw [hK0, hK1]
    simp


lemma stepUnscale_fst_le (N : ℕ) (x : Phase) : ‖(stepUnscale N x).1‖ ≤ spacingD N * ‖x‖ := by
  have hD0 : 0 ≤ spacingD N := by unfold spacingD; positivity
  unfold stepUnscale
  show ‖spacingD N • x.1‖ ≤ spacingD N * ‖x‖
  rw [norm_smul, Real.norm_of_nonneg hD0]
  exact mul_le_mul_of_nonneg_left (norm_fst_le x) hD0

/-- Position and full-norm shifts of the reference flow, from a shift `z1 - z2 = S x`. -/
lemma shift_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t L : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + L) ⊆ paddedWindow T pad) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 1) {N : ℕ} (hN : 1 ≤ (N : ℝ)) (hDL : spacingD N ≤ L) {z1 z2 x : Phase}
    (hz : z1 - z2 = stepUnscale N x) {u : ℝ} (hu : u ∈ Icc 0 L) :
    ‖(φ (t + u) t z1 - φ (t + u) t z2).1‖ ≤ (1 + Real.exp (1 + C)) * L * ‖x‖ ∧
      ‖φ (t + u) t z1 - φ (t + u) t z2‖ ≤ Real.exp (1 + C) * ‖x‖ := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hE0 : 0 ≤ Real.exp (1 + C) := (Real.exp_pos _).le
  have hExpL : Real.exp ((1 + C) * L) ≤ Real.exp (1 + C) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by linarith) hL1)
  have hExpu : Real.exp ((1 + C) * u) ≤ Real.exp (1 + C) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by linarith) (by linarith [hu.2]))
  constructor
  · have h := shell_flow_pos hf hφ ht hcov hL0 z1 z2 u hu
    rw [hz] at h
    have hA := stepUnscale_fst_le N x
    have hB : Real.exp ((1 + C) * L) * ‖stepUnscale N x‖ * u ≤ Real.exp (1 + C) * ‖x‖ * L :=
      mul_le_mul (mul_le_mul hExpL (stepUnscale_norm_le N hN x) (norm_nonneg _) hE0) hu.2 hu.1
        (mul_nonneg hE0 (norm_nonneg _))
    have hDx : spacingD N * ‖x‖ ≤ L * ‖x‖ := mul_le_mul_of_nonneg_right hDL (norm_nonneg _)
    nlinarith
  · have h := shell_flow_lip hf hφ ht hcov hL0 z1 z2 u hu
    rw [hz] at h
    exact h.trans (mul_le_mul hExpu (stepUnscale_norm_le N hN x) (norm_nonneg _) hE0)

/-- Pointwise-in-lag estimate of the first-mark difference of the centred score (row term by ST7 and
pair term from `pt_pair`). -/
theorem pt_diff {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t L : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + L) ⊆ paddedWindow T pad)
    (hL0 : 0 < L) (hL1 : L ≤ 1) {N : ℕ} (hN : 1 ≤ (N : ℝ)) (hDL : spacingD N ≤ L)
    {K : Pos → Pos} {Csh r M ball ρ Br : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ Csh / M ^ 2) (hKL : ∀ x y, ‖K x - K y‖ ≤ Csh * ‖x - y‖ / (r * M ^ 2))
    (hKs : ∀ x, 4 * r < ‖x‖ → K x = 0)
    (hrow : ∀ s ∈ paddedWindow T pad,
      ContDiff ℝ 1 (fun z : Phase => ∫ w, pairScore f K s z w ∂markLaw f s) ∧
      ∀ z : Phase, ‖fderiv ℝ (fun z : Phase => ∫ w, pairScore f K s z w ∂markLaw f s) z‖ ≤
        Br * r ^ 3 / M ^ 2)
    (hBr : 0 ≤ Br) (hCsh : 0 ≤ Csh) (hr : 0 < r) (hM : 0 < M) (hrL : r ≤ L) (hball : 8 ≤ ball)
    (hρ0 : 0 ≤ ρ) (hρ : (1 + Real.exp (1 + C)) * ρ ≤ 4)
    {u : ℝ} (hu : u ∈ Icc 0 L) (z z' e e' : Phase)
    (hn : ‖e‖ + ‖e'‖ ≤ ρ * (r / L)) :
    ‖centredScore f K (t + u) (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') -
        centredScore f K (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z')‖ ≤
      Br * Real.exp (1 + C) * r ^ 3 / M ^ 2 * ‖e - e'‖ +
        (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * r then
          C * Csh * (Real.exp (1 + C) + 2 * (1 + Real.exp (1 + C)) * Real.exp (1 + C) * ρ +
            2 * (1 + Real.exp (1 + C)) * ball) * ‖e - e'‖ / M ^ 2 *
            (1 + min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (r / L))
        else 0) := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hE0 : 0 ≤ Real.exp (1 + C) := (Real.exp_pos _).le
  have hs : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hzd : (z + stepUnscale N e) - (z + stepUnscale N e') = stepUnscale N (e - e') := by
    rw [add_sub_add_left_eq_sub, stepUnscale_sub]
  have hzd0 : (z + stepUnscale N e) - z = stepUnscale N e := add_sub_cancel_left _ _
  have hzd0' : (z + stepUnscale N e') - z = stepUnscale N e' := add_sub_cancel_left _ _
  obtain ⟨hPP1, hPP⟩ := shift_bounds hf hφ ht hcov hL0.le hL1 hN hDL hzd hu
  obtain ⟨hPQ1, hPQ⟩ := shift_bounds hf hφ ht hcov hL0.le hL1 hN hDL hzd0 hu
  obtain ⟨hP'Q1, hP'Q⟩ := shift_bounds hf hφ ht hcov hL0.le hL1 hN hDL hzd0' hu
  have hn0 : 0 ≤ ‖e‖ + ‖e'‖ := by positivity
  have hd0 : 0 ≤ ‖e - e'‖ := norm_nonneg _
  have hdn : ‖e - e'‖ ≤ ‖e‖ + ‖e'‖ := norm_sub_le _ _
  have hLE : 0 ≤ (1 + Real.exp (1 + C)) * L := mul_nonneg (by linarith) hL0.le
  have h3 : ‖φ (t + u) t (z + stepUnscale N e) - φ (t + u) t z‖ ≤
      Real.exp (1 + C) * (‖e‖ + ‖e'‖) :=
    hPQ.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg e']) hE0)
  have h5 : ‖φ (t + u) t (z + stepUnscale N e') - φ (t + u) t z‖ ≤
      Real.exp (1 + C) * (‖e‖ + ‖e'‖) :=
    hP'Q.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg e]) hE0)
  have h4 : ‖(φ (t + u) t (z + stepUnscale N e)).1 - (φ (t + u) t z).1‖ ≤
      (1 + Real.exp (1 + C)) * L * (‖e‖ + ‖e'‖) := by
    have h := hPQ1
    rw [Prod.fst_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg e']) hLE)
  have h6 : ‖(φ (t + u) t (z + stepUnscale N e')).1 - (φ (t + u) t z).1‖ ≤
      (1 + Real.exp (1 + C)) * L * (‖e‖ + ‖e'‖) := by
    have h := hP'Q1
    rw [Prod.fst_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg e]) hLE)
  have h2 : ‖((φ (t + u) t (z + stepUnscale N e)) - (φ (t + u) t (z + stepUnscale N e'))).1‖ ≤
      (1 + Real.exp (1 + C)) * L * ‖e - e'‖ := hPP1
  have hpair := pt_pair hf hs hKb hKL hKs hC hCsh hn0 hd0 hr hM hL0 hball hE0 hρ0 hρ hn hdn
    (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t (z + stepUnscale N e'))
    (φ (t + u) t z) (φ (t + u) t z') hPP h2 h3 h4 h5 h6
  have hrowb := (row_lip_of_fderiv (hrow (t + u) hs).1 (hrow (t + u) hs).2
    (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t (z + stepUnscale N e'))).trans
    (mul_le_mul_of_nonneg_left hPP (div_nonneg (mul_nonneg hBr (pow_nonneg hr.le 3)) (sq_nonneg M)))
  unfold centredScore
  rw [centreKernel_diff_first]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hpair hrowb).trans (le_of_eq ?_)
  ring

end RepulsiveChaos
