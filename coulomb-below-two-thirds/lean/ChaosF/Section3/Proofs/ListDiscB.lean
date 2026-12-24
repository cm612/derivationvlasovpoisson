module

public import ChaosF.Section3.Proofs.ListDiscA
public import ChaosF.Section3.Proofs.ListKernel

/-! # Doubled-speed grid tests and the sharp mean on the grid (`ld_`, Job 2)

For a grid test `σ` the test `ld_dbl σ` doubles the speed `U`.  Hits are preserved when the
separation constant grows by one, the test stays `Ok` at the next exponent, and the sharp mean of the
grid pair at the rounded separation `D₀ = ε ⌊D'/ε⌋` is at most `1024` times the sharp mean of the
original pair plus `N^{-10}`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The test with the speed doubled. -/
def ld_dbl (σ : VisitTest) : VisitTest := { σ with U := 2 * σ.U }

lemma ld_dbl_hit {φ : ℝ → ℝ → Phase → Phase} {t₀ K : ℝ} {σ : VisitTest} {u : ℝ} {z : Phase}
    (hK : 0 ≤ K) (hU : 0 ≤ σ.U) (h : σ.Hit φ t₀ K u z) : (ld_dbl σ).Hit φ t₀ K u z := by
  obtain ⟨hu, hp, hv⟩ := h
  refine ⟨hu, hp, ?_⟩
  have h2 : K * σ.U ≤ K * (2 * σ.U) := mul_le_mul_of_nonneg_left (by linarith) hK
  exact le_trans hv h2

lemma ld_dbl_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N k : ℕ} (hN : 2 ≤ N) {σ : VisitTest}
    (h : σ.Ok φ t₀ N k) : (ld_dbl σ).Ok φ t₀ N (k + 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hpath, hslab, hmesh, hpoly⟩ := h
  have hBp := hpoly σ.B (by simp)
  have hUp := hpoly σ.U (by simp)
  rw [vc_rpow_neg] at hBp hUp
  obtain ⟨hBl, hBu⟩ := hBp
  obtain ⟨hUl, hUu⟩ := hUp
  have hXpos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (by linarith) k
  have hkk : (N : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := pow_le_pow_right₀ hN1 (by omega)
  have hsucc : 2 * (N : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  have hBpos : 0 < σ.B := lt_of_lt_of_le (inv_pos.2 hXpos) hBl
  have hUpos : 0 < σ.U := lt_of_lt_of_le (inv_pos.2 hXpos) hUl
  have hpath' : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ (k + 1) ∧
      ((ld_dbl σ).path = (fun u => ref φ t₀ u z) ∨
        ((ld_dbl σ).path = fun u => (z.1 + u • z.2, z.2)) ∧ (ld_dbl σ).B ≤ (ld_dbl σ).U ^ 2) := by
    obtain ⟨z, hz, hp⟩ := hpath
    refine ⟨z, hz.trans hkk, ?_⟩
    rcases hp with hp | ⟨hp, hBU⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp, by show σ.B ≤ (2 * σ.U) ^ 2; nlinarith [sq_nonneg σ.U]⟩
  refine ⟨hpath', hslab, ?_, ?_⟩
  · -- mesh: `σ.B / (2 σ.U) ≤ σ.B / σ.U ≤ len`
    show σ.B / (2 * σ.U) ≤ σ.len
    have h1 : σ.B / (2 * σ.U) ≤ σ.B / σ.U :=
      div_le_div_of_nonneg_left hBpos.le hUpos (by linarith)
    exact le_trans h1 hmesh
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [vc_rpow_neg]
    rcases hx with hx | hx
    · rw [hx]
      show ((N : ℝ) ^ (k + 1))⁻¹ ≤ σ.B ∧ σ.B ≤ (N : ℝ) ^ (k + 1)
      exact ⟨le_trans (inv_anti₀ hXpos hkk) hBl, le_trans hBu hkk⟩
    · rw [hx]
      show ((N : ℝ) ^ (k + 1))⁻¹ ≤ 2 * σ.U ∧ 2 * σ.U ≤ (N : ℝ) ^ (k + 1)
      exact ⟨le_trans (inv_anti₀ hXpos hkk) (by linarith), by linarith⟩

/-- The sharp mean of a pair of tests as a set integral over the rectangle of the slabs. -/
lemma ld_ms_eq {D : ℝ} (hD : 0 < D) (τ τ' : VisitTest) (h1 : 0 ≤ τ.len) (h2 : 0 ≤ τ'.len) :
    τ.meanSharp D τ' = (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D q := by
  have hint : ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) =
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D q :=
    sg_iter hD (by linarith) (by linarith)
  unfold VisitTest.meanSharp
  rw [hint]

/-- The rounded separation `ε ⌊D'/ε⌋` on the grid of mesh `ε`. -/
noncomputable def ld_D0 (ε D' : ℝ) : ℝ := ε * ⌊D' / ε⌋

lemma ld_D0_le {ε D' : ℝ} (hε : 0 < ε) : ld_D0 ε D' ≤ D' := by
  unfold ld_D0
  have h := mul_le_mul_of_nonneg_left (Int.floor_le (D' / ε)) hε.le
  have e : ε * (D' / ε) = D' := by field_simp
  linarith

lemma ld_D0_gt {ε D' : ℝ} (hε : 0 < ε) : D' < ld_D0 ε D' + ε := by
  unfold ld_D0
  have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (D' / ε)) hε
  have e : ε * (D' / ε) = D' := by field_simp
  rw [mul_add, mul_one, e] at h
  linarith

/-- The mesh facts: for `m' ≥ (9m + 24)/3`, `1000 X³ ε ≤ 1` and `81920 X⁹ ε N¹⁰ ≤ 1`, with `X = N^m`. -/
lemma ld_eps_small {N m m' : ℕ} (hN : 2 ≤ N) (hm : 9 * m + 24 ≤ 3 * m') :
    1000 * ((N : ℝ) ^ m) ^ 3 * vc_eps N m' ≤ 1 ∧ 81920 * ((N : ℝ) ^ m) ^ 9 * vc_eps N m' * (N : ℝ) ^ 10 ≤ 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hprod : (N : ℝ) ^ 3 * ((N : ℝ) ^ m') ^ 3 = (N : ℝ) ^ (3 * m' + 3) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hεeq : vc_eps N m' = ((N : ℝ) ^ (3 * m' + 3))⁻¹ := by
    unfold vc_eps; rw [hprod, one_div]
  have hY : (0 : ℝ) < (N : ℝ) ^ (3 * m' + 3) := by positivity
  have hεnn : 0 ≤ vc_eps N m' := (vc_eps_pos hN m').le
  rw [hεeq]
  constructor
  · have h1 : (1000 : ℝ) ≤ (N : ℝ) ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hN' 10
      norm_num at this ⊢; linarith
    have h2 : ((N : ℝ) ^ m) ^ 3 = (N : ℝ) ^ (3 * m) := by rw [← pow_mul]; ring_nf
    have h3 : (N : ℝ) ^ (3 * m + 10) ≤ (N : ℝ) ^ (3 * m' + 3) := pow_le_pow_right₀ hN1 (by omega)
    have key : 1000 * ((N : ℝ) ^ m) ^ 3 ≤ (N : ℝ) ^ (3 * m' + 3) := by
      calc 1000 * ((N : ℝ) ^ m) ^ 3 ≤ (N : ℝ) ^ 10 * (N : ℝ) ^ (3 * m) := by
            rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (N : ℝ) ^ (3 * m + 10) := by rw [← pow_add]; ring_nf
        _ ≤ _ := h3
    calc 1000 * ((N : ℝ) ^ m) ^ 3 * ((N : ℝ) ^ (3 * m' + 3))⁻¹
        ≤ (N : ℝ) ^ (3 * m' + 3) * ((N : ℝ) ^ (3 * m' + 3))⁻¹ :=
          mul_le_mul_of_nonneg_right key (inv_nonneg.2 hY.le)
      _ = 1 := mul_inv_cancel₀ hY.ne'
  · have h17 : (81920 : ℝ) ≤ (N : ℝ) ^ 17 := by
      have := pow_le_pow_left₀ (by norm_num) hN' 17
      norm_num at this ⊢; linarith
    have h9 : ((N : ℝ) ^ m) ^ 9 = (N : ℝ) ^ (9 * m) := by rw [← pow_mul]; ring_nf
    have h4 : (N : ℝ) ^ (9 * m + 27) ≤ (N : ℝ) ^ (3 * m' + 3) := pow_le_pow_right₀ hN1 (by omega)
    have key : 81920 * ((N : ℝ) ^ m) ^ 9 * (N : ℝ) ^ 10 ≤ (N : ℝ) ^ (3 * m' + 3) := by
      calc 81920 * ((N : ℝ) ^ m) ^ 9 * (N : ℝ) ^ 10 ≤ (N : ℝ) ^ 17 * (N : ℝ) ^ (9 * m) * (N : ℝ) ^ 10 := by
            rw [h9]; gcongr
        _ = (N : ℝ) ^ (9 * m + 27) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ _ := h4
    calc 81920 * ((N : ℝ) ^ m) ^ 9 * ((N : ℝ) ^ (3 * m' + 3))⁻¹ * (N : ℝ) ^ 10
        = (81920 * ((N : ℝ) ^ m) ^ 9 * (N : ℝ) ^ 10) * ((N : ℝ) ^ (3 * m' + 3))⁻¹ := by ring
      _ ≤ (N : ℝ) ^ (3 * m' + 3) * ((N : ℝ) ^ (3 * m' + 3))⁻¹ :=
          mul_le_mul_of_nonneg_right key (inv_nonneg.2 hY.le)
      _ = 1 := mul_inv_cancel₀ hY.ne'

/-- The grid relation between a test `τ` and a grid test `σ` (the conclusions of `ld_disc_all` and of the slab
bounds of `σ` and `τ`). -/
def ld_Rel (ε : ℝ) (τ σ : VisitTest) : Prop :=
  σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧ σ.len ≤ τ.len + 2 * ε ∧
  τ.B ≤ σ.B ∧ σ.B ≤ τ.B + 3 * ε ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
  0 ≤ σ.start ∧ σ.start + σ.len ≤ 1 ∧ 0 ≤ τ.start ∧ τ.start + τ.len ≤ 1 ∧ 0 ≤ τ.len ∧ 0 ≤ σ.len

lemma ld_ratio_core {X ε τU D₀ : ℝ} (hX : 1 ≤ X) (hε0 : 0 ≤ ε) (hε : 1000 * X ^ 3 * ε ≤ 1)
    (hτlo : X⁻¹ ≤ τU) (hτhi : τU ≤ X) (hD : X⁻¹ / 2 ≤ D₀) :
    3 * ε + τU * ε / 8 ≤ D₀ * τU / 8 := by
  have hXp : 0 < X := by linarith
  have hX0 : X ≠ 0 := hXp.ne'
  have hu0 : 0 < X⁻¹ := inv_pos.2 hXp
  have hu : X⁻¹ * X = 1 := inv_mul_cancel₀ hX0
  have h1 : (3 + τU / 8) * ε ≤ (3 + X / 8) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
  have h2 : (3 + X / 8) * ε * X ^ 2 ≤ 1 / 16 := by
    have a1 : (3 + X / 8) ≤ 4 * X := by linarith
    have a2 : (3 + X / 8) * ε * X ^ 2 ≤ 4 * X * ε * X ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right a1 hε0
    have a3 : 4 * X * ε * X ^ 2 = 4 * (1000 * X ^ 3 * ε) / 1000 := by ring
    have a4 : X ≤ X ^ 3 := by nlinarith
    nlinarith [a2, a3, hε]
  have h3 : (3 + X / 8) * ε ≤ (X⁻¹) ^ 2 / 16 := by
    have e : (3 + X / 8) * ε = ((3 + X / 8) * ε * X ^ 2) * (X⁻¹) ^ 2 := by
      field_simp
    rw [e]
    have hsq : 0 ≤ (X⁻¹) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right h2 hsq
    have e2 : (1 / 16 : ℝ) * (X⁻¹) ^ 2 = (X⁻¹) ^ 2 / 16 := by ring
    linarith
  have h4 : (X⁻¹) ^ 2 / 2 ≤ D₀ * τU := by
    have hu1 : 0 ≤ X⁻¹ / 2 := by linarith
    calc (X⁻¹) ^ 2 / 2 = (X⁻¹ / 2) * X⁻¹ := by ring
      _ ≤ D₀ * τU := mul_le_mul hD hτlo hu0.le (le_trans hu1 hD)
  have h5 : (3 + τU / 8) * ε ≤ D₀ * τU / 8 := by
    have e3 : D₀ * τU / 8 ≥ (X⁻¹) ^ 2 / 16 := by linarith
    linarith
  linarith

lemma ld_ratio {X ε D' D₀ τB τU σB σU : ℝ} (hX : 1 ≤ X) (hε0 : 0 ≤ ε) (hε : 1000 * X ^ 3 * ε ≤ 1)
    (hτlo : X⁻¹ ≤ τU) (hτhi : τU ≤ X) (hD : X⁻¹ / 2 ≤ D₀) (hD'e : D' ≤ D₀ + ε)
    (hτU0 : 0 < τU) (hτσU : τU ≤ σU) (hσB : σB ≤ τB + 3 * ε) (hτB : τB / τU ≤ D' / 8) :
    σB / (2 * σU) ≤ D₀ / 8 := by
  have hτB' : τB ≤ D' / 8 * τU := (div_le_iff₀ hτU0).1 hτB
  have hcore := ld_ratio_core hX hε0 hε hτlo hτhi hD
  have hσU0 : 0 < σU := lt_of_lt_of_le hτU0 hτσU
  have hu : 0 < X⁻¹ := inv_pos.2 (by linarith)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * σU)]
  have e1 : D' * τU ≤ (D₀ + ε) * τU := mul_le_mul_of_nonneg_right hD'e hτU0.le
  have e2 : D₀ * τU ≤ D₀ * σU := mul_le_mul_of_nonneg_left hτσU (by linarith)
  linarith [hσB, hτB', e1, e2, hcore]

/-- The sharp mean of the doubled grid pair at the rounded separation is at most `1024` times the sharp mean
of the original pair plus `M⁻¹`, where `81920 X⁹ ε M ≤ 1`. -/
lemma ld_pair {X ε D' M : ℝ} (hX : 1 ≤ X) (hε0 : 0 < ε)
    (hε1 : 1000 * X ^ 3 * ε ≤ 1) (hε2 : 81920 * X ^ 9 * ε * M ≤ 1) (hM : 0 < M) (hD' : X⁻¹ ≤ D')
    {τ τ' σ σ' : VisitTest} (hτU : X⁻¹ ≤ τ.U ∧ τ.U ≤ X) (hτB : X⁻¹ ≤ τ.B ∧ τ.B ≤ X)
    (hτ'U : X⁻¹ ≤ τ'.U ∧ τ'.U ≤ X) (hτ'B : X⁻¹ ≤ τ'.B ∧ τ'.B ≤ X)
    (hσ : ld_Rel ε τ σ) (hσ' : ld_Rel ε τ' σ') :
    (ld_dbl σ).meanSharp (ld_D0 ε D') (ld_dbl σ') ≤ 1024 * τ.meanSharp D' τ' + M⁻¹ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hσ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hσ'
  have hXp : 0 < X := by linarith
  have hu0 : 0 < X⁻¹ := inv_pos.2 hXp
  have hXu : X⁻¹ * X = 1 := inv_mul_cancel₀ hXp.ne'
  -- the separation: `ε ≤ X⁻¹ / 2`, and `D₀ ≥ X⁻¹ / 2`
  have hεhalf : ε ≤ X⁻¹ / 2 := by
    have hX3 : X ≤ X ^ 3 := le_self_pow₀ hX (by norm_num)
    have h2 : 2 * X * ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hX3 hε0.le]
    have h3 : X⁻¹ * (2 * X * ε) = 2 * ε := by field_simp
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    linarith
  have hD₀lo' := ld_D0_gt (D' := D') hε0
  have hD₀le := ld_D0_le (D' := D') hε0
  generalize hD₀def : ld_D0 ε D' = D₀ at hD₀lo' hD₀le ⊢
  have hD₀lo : X⁻¹ / 2 ≤ D₀ := by linarith
  have hD₀pos : 0 < D₀ := by linarith
  -- the constant of the kernel at `D₀`
  have hc0 : ((D₀ / 2) ^ 3)⁻¹ ≤ 64 * X ^ 3 := by
    have hq : X⁻¹ / 4 ≤ D₀ / 2 := by linarith
    have h1 : ((D₀ / 2) ^ 3)⁻¹ ≤ ((X⁻¹ / 4) ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) hq 3)
    have e : ((X⁻¹ / 4) ^ 3)⁻¹ = 64 * X ^ 3 := by field_simp; ring
    linarith
  have hc0nn : 0 ≤ ((D₀ / 2) ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) 3)
  -- the product of the speeds and widths
  have hP0 : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 := by
    have := hτU.1; have := hτ'U.1
    have hB : 0 ≤ τ.B := by linarith [hτB.1]
    have hB' : 0 ≤ τ'.B := by linarith [hτ'B.1]
    have hU : 0 ≤ τ.U := by linarith [hτU.1]
    have hU' : 0 ≤ τ'.U := by linarith [hτ'U.1]
    positivity
  have hPX : τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 ≤ X ^ 6 := by
    have hB : 0 ≤ τ.B := by linarith [hτB.1]
    have hB' : 0 ≤ τ'.B := by linarith [hτ'B.1]
    have hU : 0 ≤ τ.U := by linarith [hτU.1]
    have hU' : 0 ≤ τ'.U := by linarith [hτ'U.1]
    have s1 : τ.B ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hB hτB.2 2
    have s2 : τ'.B ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hB' hτ'B.2 2
    have m1 : τ.U * τ'.U ≤ X * X := mul_le_mul hτU.2 hτ'U.2 hU' (by linarith)
    have m2 : τ.B ^ 2 * τ'.B ^ 2 ≤ X ^ 2 * X ^ 2 := mul_le_mul s1 s2 (by positivity) (by positivity)
    have m3 := mul_le_mul m1 m2 (by positivity) (by positivity)
    have e : X * X * (X ^ 2 * X ^ 2) = X ^ 6 := by ring
    have e' : τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 = (τ.U * τ'.U) * (τ.B ^ 2 * τ'.B ^ 2) := by ring
    rw [e']
    linarith [m3, e]
  have hτB0 : 0 ≤ τ.B := le_trans hu0.le hτB.1
  have hτ'B0 : 0 ≤ τ'.B := le_trans hu0.le hτ'B.1
  have hτU0 : 0 ≤ τ.U := le_trans hu0.le hτU.1
  have hτ'U0 : 0 ≤ τ'.U := le_trans hu0.le hτ'U.1
  have hσB0 : 0 ≤ σ.B := le_trans hτB0 a4
  have hσ'B0 : 0 ≤ σ'.B := le_trans hτ'B0 b4
  have hσU0 : 0 ≤ σ.U := le_trans hτU0 a7
  have hσ'U0 : 0 ≤ σ'.U := le_trans hτ'U0 b7
  -- the speeds and widths of the doubled grid pair against the original
  have hU1 : σ.U * σ'.U ≤ (2 * τ.U) * (2 * τ'.U) := mul_le_mul a8 b8 hσ'U0 (by linarith)
  have hB1 : σ.B ^ 2 * σ'.B ^ 2 ≤ (2 * τ.B) ^ 2 * (2 * τ'.B) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hσB0 a6 2) (pow_le_pow_left₀ hσ'B0 b6 2) (sq_nonneg _) (by positivity)
  have hUB := mul_le_mul hU1 hB1 (by positivity) (by positivity)
  have hQ : 4 * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 ≤ 256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) := by
    have e : 4 * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 = 4 * (σ.U * σ'.U * (σ.B ^ 2 * σ'.B ^ 2)) := by ring
    have e' : 256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) =
        4 * ((2 * τ.U) * (2 * τ'.U) * ((2 * τ.B) ^ 2 * (2 * τ'.B) ^ 2)) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hUB (by norm_num)
  have hQ0 : 0 ≤ 4 * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 := by positivity
  -- the sharp means as set integrals
  have hD'pos : 0 < D' := lt_of_lt_of_le hu0 hD'
  have hσlen : 0 ≤ σ.len := a14
  have hσ'len : 0 ≤ σ'.len := b14
  have e1 : (ld_dbl σ).meanSharp D₀ (ld_dbl σ') = (4 * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2) *
      ∫ q in Ioc σ.start (σ.start + σ.len) ×ˢ Ioc σ'.start (σ'.start + σ'.len), sg_F D₀ q := by
    rw [ld_ms_eq hD₀pos (ld_dbl σ) (ld_dbl σ') hσlen hσ'len]
    simp only [ld_dbl]
    ring
  have e2 : τ.meanSharp D' τ' = (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    ld_ms_eq hD'pos τ τ' a13 b13
  have hIσ0 : 0 ≤ ∫ q in Ioc σ.start (σ.start + σ.len) ×ˢ Ioc σ'.start (σ'.start + σ'.len), sg_F D₀ q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D₀ q
  have hIτ0 : 0 ≤ ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D' q
  have hmain := ld_main_int (D₀ := D₀) (D' := D') (ε := ε) (a := τ.start) (b := τ.start + τ.len)
    (c := τ'.start) (d := τ'.start + τ'.len) (a' := σ.start) (b' := σ.start + σ.len)
    (c' := σ'.start) (d' := σ'.start + σ'.len) hD₀pos hD₀le (by linarith) hε0.le
    (by linarith) (by linarith) a1 a2 b1 b2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hPI : 0 ≤ (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    mul_nonneg hP0 hIτ0
  have hc5 : 0 ≤ ((D₀ / 2) ^ 3)⁻¹ * (5 * ε) := mul_nonneg hc0nn (by linarith)
  have step1 := mul_le_mul_of_nonneg_left hmain hQ0
  have step2 := mul_le_mul_of_nonneg_right hQ
    (add_nonneg hIτ0 hc5 : (0 : ℝ) ≤ (∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) + ((D₀ / 2) ^ 3)⁻¹ * (5 * ε))
  -- the error term
  have hMi : 81920 * X ^ 9 * ε ≤ M⁻¹ := by
    have hM0 : M ≠ 0 := hM.ne'
    calc 81920 * X ^ 9 * ε = (81920 * X ^ 9 * ε * M) * M⁻¹ := by field_simp
      _ ≤ 1 * M⁻¹ := mul_le_mul_of_nonneg_right hε2 (inv_nonneg.2 hM.le)
      _ = M⁻¹ := one_mul _
  have hPc : (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ((D₀ / 2) ^ 3)⁻¹ ≤ X ^ 6 * (64 * X ^ 3) :=
    mul_le_mul hPX hc0 hc0nn (by positivity)
  have hErr : 256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (((D₀ / 2) ^ 3)⁻¹ * (5 * ε)) ≤ M⁻¹ := by
    have e : 256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (((D₀ / 2) ^ 3)⁻¹ * (5 * ε)) =
        1280 * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ((D₀ / 2) ^ 3)⁻¹) * ε := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hPc hε0.le
    have e4 : 1280 * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ((D₀ / 2) ^ 3)⁻¹) * ε =
        1280 * (((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ((D₀ / 2) ^ 3)⁻¹) * ε) := by ring
    have e2 : 1280 * (X ^ 6 * (64 * X ^ 3) * ε) = 81920 * X ^ 9 * ε := by ring
    linarith [h1, e4, e2, hMi]
  rw [e1, e2]
  have e5 : 256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ((∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) +
        ((D₀ / 2) ^ 3)⁻¹ * (5 * ε)) =
      256 * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) +
      256 * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (((D₀ / 2) ^ 3)⁻¹ * (5 * ε)) := by ring
  linarith [step1, step2, e5, hErr, hPI]

end ChaosF.Proofs
