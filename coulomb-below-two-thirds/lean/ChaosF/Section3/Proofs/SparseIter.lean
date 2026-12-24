module

public import ChaosF.Section3.Proofs.SparseL7
public import ChaosF.Section3.Proofs.SparseDlow6

/-! # Part F, Section 3: the iteration of the sparse estimate (`sparse_part`, final step)

The step bound `calZ R ≤ a (k + calZ(L^12 R))` with `a = C L^{m_S} N^{-ν}` is iterated `J` times
from `R₀ = L^{mf} R_♭`, and the polynomial bound of `calZ` closes the iteration. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Growth of a power of the logarithmic scale: `C L^p ≤ N^δ` for `N` large. -/
lemma si_growth (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (hC : 0 < C) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → C * logScale N ^ p ≤ (N : ℝ) ^ δ := by
  have hlo : (fun x : ℝ => Real.log x ^ (p : ℝ)) =o[atTop] (fun x : ℝ => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop (p : ℝ) hδ
  have h2 : (0 : ℝ) < 1 / (C * (2 : ℝ) ^ δ) := by positivity
  have hb : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (p : ℝ)‖ ≤ 1 / (C * (2 : ℝ) ^ δ) * ‖x ^ δ‖ :=
    hlo.bound h2
  have ht : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hev : ∀ᶠ N : ℕ in atTop, ‖Real.log (2 * (N : ℝ)) ^ (p : ℝ)‖ ≤
      1 / (C * (2 : ℝ) ^ δ) * ‖(2 * (N : ℝ)) ^ δ‖ := ht.eventually hb
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have h : ‖Real.log (2 * (N : ℝ)) ^ (p : ℝ)‖ ≤
      1 / (C * (2 : ℝ) ^ δ) * ‖(2 * (N : ℝ)) ^ δ‖ := hN₁ N hNN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hLnn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hpow : logScale N ^ p = Real.log (2 * (N : ℝ)) ^ (p : ℝ) := by
    rw [hL, Real.rpow_natCast]
  have h2N : (2 * (N : ℝ)) ^ δ = (2 : ℝ) ^ δ * (N : ℝ) ^ δ := Real.mul_rpow (by norm_num) hN0.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLnn _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), h2N] at h
  rw [hpow]
  have hC' : C * (1 / (C * (2 : ℝ) ^ δ)) * (2 : ℝ) ^ δ = 1 := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left h hC.le
  calc C * Real.log (2 * (N : ℝ)) ^ (p : ℝ)
      ≤ C * (1 / (C * (2 : ℝ) ^ δ) * ((2 : ℝ) ^ δ * (N : ℝ) ^ δ)) := hmul
    _ = (C * (1 / (C * (2 : ℝ) ^ δ)) * (2 : ℝ) ^ δ) * (N : ℝ) ^ δ := by ring
    _ = (N : ℝ) ^ δ := by rw [hC', one_mul]

/-- The pure iteration: `x₀ ≤ 2ak + a^J x_J` from `x_j ≤ a(k + x_{j+1})` with `0 ≤ a ≤ 1/2`. -/
lemma si_iter (a k : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hk : 0 ≤ k) (J : ℕ) (x : ℕ → ℝ)
    (hx : ∀ j < J, x j ≤ a * (k + x (j + 1))) :
    x 0 ≤ 2 * a * k + a ^ J * x J := by
  have key : ∀ n j : ℕ, j + n = J → x j ≤ 2 * a * k + a ^ n * x J := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hjJ : j = J := by omega
      subst hjJ
      simp only [pow_zero, one_mul]
      nlinarith [mul_nonneg (mul_nonneg ha0 hk) ha0]
    | succ n ih =>
      intro j hj
      have h1 := hx j (by omega)
      have h2 := ih (j + 1) (by omega)
      have h3 : a * x (j + 1) ≤ a * (2 * a * k + a ^ n * x J) := mul_le_mul_of_nonneg_left h2 ha0
      have hak : 0 ≤ a * k := mul_nonneg ha0 hk
      have h4 : 2 * a * a * k ≤ a * k := by nlinarith
      calc x j ≤ a * (k + x (j + 1)) := h1
        _ = a * k + a * x (j + 1) := by ring
        _ ≤ a * k + a * (2 * a * k + a ^ n * x J) := by linarith
        _ = a * k + 2 * a * a * k + a ^ n * a * x J := by ring
        _ ≤ 2 * a * k + a ^ (n + 1) * x J := by rw [pow_succ]; nlinarith
  exact key J 0 (by omega) |>.trans (le_of_eq (by simp))

/-- Reduction of `sparse_part` to the step bound and the polynomial bound of `calZ`. -/
theorem si_assemble (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m mf : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hstep : ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ mS N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        calZ ζ P A entry γ f tf M₀ R ≤
          C * logScale N ^ mS * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)))
    (hpoly : ∀ M₀ : ℕ, ∃ e N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → R ≤ P.R1 N → calZ ζ P A entry γ f tf M₀ R ≤ (N : ℝ) ^ e) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
        sparseSum ζ P A entry γ tf (logScale N ^ mf * P.Rflat N) ≤ (N : ℝ) ^ (-c') * P.k := by
  obtain ⟨M₁, hM⟩ := hstep
  obtain ⟨C, hC, mS, Ns, hS⟩ := hM M₁ le_rfl
  obtain ⟨e, Np, hP⟩ := hpoly M₁
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ν / 2) 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ ν / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈2 * ((e : ℝ) + 1) / ν⌉₊ := ⟨_, rfl⟩
  have hJx : 2 * ((e : ℝ) + 1) / ν ≤ (J : ℝ) := by rw [hJdef]; exact Nat.le_ceil _
  have hJ2 : (e : ℝ) + 1 ≤ ν / 2 * J := by
    have := (div_le_iff₀ hν).1 hJx
    linarith
  obtain ⟨N₂, h2⟩ := si_growth mS (by positivity : (0 : ℝ) < ν / 2) C hC
  obtain ⟨N₃, h3⟩ := si_growth 0 (by positivity : (0 : ℝ) < ν / 2) 2 (by norm_num)
  obtain ⟨N₄, h4⟩ := si_growth (12 * J + 3 + mf) (by positivity : (0 : ℝ) < ν / 4) 1 (by norm_num)
  obtain ⟨N₅, h5⟩ := si_growth 0 (by positivity : (0 : ℝ) < δ / 2) 3 (by norm_num)
  refine ⟨δ / 2, by positivity, Ns + Np + N₂ + N₃ + N₄ + N₅ + 4, fun N hN hN2 P hPν hA tf htf A entry γ f hG => ?_⟩
  have hN4 : 4 ≤ N := by omega
  have hS' := hS N (by omega) hN4 P hPν hA tf htf A entry γ f hG
  have hP' := hP N (by omega) hN4 P hPν hA tf htf A entry γ f hG
  have h2N := h2 N (by omega)
  have h3N := h3 N (by omega)
  have h4N := h4 N (by omega)
  have h5N := h5 N (by omega)
  obtain ⟨hp, hk1, hε, hH, hWr, hW⟩ := hA.pos
  have h0 : 0 ≤ tf := htf.1
  have hk0 : 0 ≤ P.k := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ logScale N := st_logScale_one (by omega)
  have hL0 : 0 ≤ logScale N := by linarith
  -- the Rflat identity
  have hRfl : P.Rflat N = (N : ℝ) ^ (-ν / 4) * ((N : ℝ) ^ ν * P.W) := by
    unfold Params.Rflat Params.R1; rw [hPν]
  have hRflnn : 0 ≤ P.Rflat N := by rw [hRfl]; positivity
  have hcancel : (N : ℝ) ^ (ν / 4) * (N : ℝ) ^ (-ν / 4) = 1 := by
    rw [← Real.rpow_add hN0, show ν / 4 + -ν / 4 = 0 by ring, Real.rpow_zero]
  have hNRfl : (N : ℝ) ^ (ν / 4) * P.Rflat N = P.R1 N := by
    rw [hRfl]
    unfold Params.R1; rw [hPν, ← mul_assoc, hcancel, one_mul]
  have hWrR : P.Wr ≤ P.Rflat N := by
    rw [hRfl]
    have hc1 : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hc2 : 1 ≤ (N : ℝ) ^ (-ν / 4) * (N : ℝ) ^ ν := by
      rw [← Real.rpow_add hN0]; exact Real.one_le_rpow hN1 (by linarith)
    have hW0 : 0 ≤ P.W := hW.le
    calc P.Wr ≤ (N : ℝ) ^ (-c) * P.W := hA.Wr_W
      _ ≤ 1 * P.W := mul_le_mul_of_nonneg_right hc1 hW0
      _ ≤ ((N : ℝ) ^ (-ν / 4) * (N : ℝ) ^ ν) * P.W := mul_le_mul_of_nonneg_right hc2 hW0
      _ = (N : ℝ) ^ (-ν / 4) * ((N : ℝ) ^ ν * P.W) := by ring
  -- the radii R j = L^(12 j + mf) Rflat
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ j, R j = logScale N ^ (12 * j + mf) * P.Rflat N :=
    ⟨fun j => logScale N ^ (12 * j + mf) * P.Rflat N, fun j => rfl⟩
  have hRf : ∀ j, P.Rflat N ≤ R j := fun j => by
    rw [hR]; exact le_mul_of_one_le_left hRflnn (one_le_pow₀ hL1)
  have hRW : ∀ j, P.Wr ≤ R j := fun j => hWrR.trans (hRf j)
  have hLR : ∀ j, logScale N ^ 12 * R j = R (j + 1) := fun j => by
    rw [hR, hR]; ring
  have hTop : logScale N ^ (12 * J + 3 + mf) * P.Rflat N ≤ P.R1 N := by
    rw [← hNRfl]
    exact mul_le_mul_of_nonneg_right (by linarith [h4N]) hRflnn
  have hRJ1 : R J ≤ P.R1 N := by
    rw [hR]
    calc logScale N ^ (12 * J + mf) * P.Rflat N ≤ logScale N ^ (12 * J + 3 + mf) * P.Rflat N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hRflnn
      _ ≤ P.R1 N := hTop
  have hLj : ∀ j < J, logScale N ^ 15 * R j ≤ P.R1 N := fun j hj => by
    rw [hR]
    calc logScale N ^ 15 * (logScale N ^ (12 * j + mf) * P.Rflat N)
        = logScale N ^ (15 + 12 * j + mf) * P.Rflat N := by ring
      _ ≤ logScale N ^ (12 * J + 3 + mf) * P.Rflat N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hRflnn
      _ ≤ P.R1 N := hTop
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = C * logScale N ^ mS * (N : ℝ) ^ (-ν) := ⟨_, rfl⟩
  have hx : ∀ j < J, calZ ζ P A entry γ f tf M₁ (R j) ≤
      a * (P.k + calZ ζ P A entry γ f tf M₁ (R (j + 1))) := by
    intro j hj
    have hj' := hS' (R j) (hRW j) (hRf j) (hLj j hj)
    rw [hLR j] at hj'
    rw [ha]; exact hj'
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg hL0 mS)) (Real.rpow_nonneg hN0.le _)
  have hAa : a ≤ (N : ℝ) ^ (-ν / 2) := by
    have hq : (N : ℝ) ^ (ν / 2) * (N : ℝ) ^ (-ν) = (N : ℝ) ^ (-ν / 2) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [ha, ← hq]
    exact mul_le_mul_of_nonneg_right h2N (Real.rpow_nonneg hN0.le _)
  have hA12 : a ≤ 1 / 2 := by
    have hq2 : (N : ℝ) ^ (-ν / 2) * (N : ℝ) ^ (ν / 2) = 1 := by
      rw [← Real.rpow_add hN0, show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero]
    have h3' : 2 ≤ (N : ℝ) ^ (ν / 2) := by simpa using h3N
    have hX : 0 ≤ (N : ℝ) ^ (-ν / 2) := Real.rpow_nonneg hN0.le _
    have hm := mul_le_mul_of_nonneg_left h3' hX
    linarith
  have hit := si_iter a P.k ha0 hA12 hk0 J (fun j => calZ ζ P A entry γ f tf M₁ (R j)) hx
  have hRJ := hP' (R J) (hRW J) hRJ1
  have hpowle : a ^ J ≤ ((N : ℝ) ^ (-ν / 2)) ^ J := pow_le_pow_left₀ ha0 hAa J
  have hpowN : ((N : ℝ) ^ (-ν / 2)) ^ J = (N : ℝ) ^ ((-ν / 2) * J) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hexp : (N : ℝ) ^ ((-ν / 2) * J) * (N : ℝ) ^ (e : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hfin1 : a ^ J * calZ ζ P A entry γ f tf M₁ (R J) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    calc a ^ J * calZ ζ P A entry γ f tf M₁ (R J) ≤ a ^ J * (N : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left hRJ (pow_nonneg ha0 J)
      _ ≤ ((N : ℝ) ^ (-ν / 2)) ^ J * (N : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right hpowle (pow_nonneg hN0.le _)
      _ = (N : ℝ) ^ ((-ν / 2) * J) * (N : ℝ) ^ (e : ℝ) := by rw [hpowN, Real.rpow_natCast]
      _ ≤ (N : ℝ) ^ (-1 : ℝ) := hexp
  -- the numerical end
  have hδN : (N : ℝ) ^ (-ν / 2) ≤ (N : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hak : a * P.k ≤ (N : ℝ) ^ (-δ) * P.k :=
    mul_le_mul_of_nonneg_right (hAa.trans hδN) hk0
  have hsplit : (N : ℝ) ^ (-δ) = (N : ℝ) ^ (-(δ / 2)) * (N : ℝ) ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hNinv : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hY : (N : ℝ) ^ (-(δ / 2)) * (N : ℝ) ^ (δ / 2) = 1 := by
    rw [← Real.rpow_add hN0, show -(δ / 2) + δ / 2 = 0 by ring, Real.rpow_zero]
  have h5' : 3 ≤ (N : ℝ) ^ (δ / 2) := by simpa using h5N
  set X : ℝ := (N : ℝ) ^ (-(δ / 2)) with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN0.le _
  have hX3 : 3 * X ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left h5' hX0
    linarith
  have hcal0 : calZ ζ P A entry γ f tf M₁ (R 0) ≤ X * P.k := by
    have e1 : X * X ≤ X * X * P.k := le_mul_of_one_le_right (mul_nonneg hX0 hX0) hk1
    have e2 : 3 * X * (X * P.k) ≤ 1 * (X * P.k) :=
      mul_le_mul_of_nonneg_right hX3 (mul_nonneg hX0 hk0)
    rw [hsplit] at hak hNinv
    linarith [hit, hfin1, hak, hNinv, e1, e2]
  have hz : 0 ≤ calL ζ P A entry γ f tf M₁ (R 0) := calL_nonneg ζ P A entry γ f tf M₁ (R 0) hWr hε h0
  have hR0eq : R 0 = logScale N ^ mf * P.Rflat N := by rw [hR]; simp
  rw [← hR0eq]
  calc sparseSum ζ P A entry γ tf (R 0) ≤ calZ ζ P A entry γ f tf M₁ (R 0) := by
        unfold calZ; linarith
    _ ≤ X * P.k := hcal0
  
end ChaosF.Proofs
