module

public import ChaosF.Final.Proofs.ThpLoc6

/-! # Job T2d, part 4: the local fixed point for tail data (Part A `exists_leFixedPoint`).

The iteration `F (n+1) t = fin ∘ φⁿ_{0, clamp t}` with the class `IsLEClass'`, the Volterra
estimate of the field differences (`thpT_field_sub_all`, for the maps `ψⁿ τ = φⁿ_{0,τ}` and their
inverses `χⁿ τ = φⁿ_{τ,0}`), the uniform limit `Ψ` with inverse `X` (`IsLEClass'.of_tendstoUniformly'`)
and the identification `Ψ τ = φ_{0,τ}` of the limit flow. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Inverse property of a characteristic family: `φ a b (φ b a z) = z`. -/
theorem thpT_flow_inv {φ : ℝ → ℝ → Phase → Phase}
    (hgrp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z) (a b : ℝ)
    (z : Phase) : φ a b (φ b a z) = z := by
  rw [hgrp, hself]

/-- The density constant `B₁` of a datum is nonnegative. -/
theorem thpT_B_nonneg {fin : Phase → ℝ} {c B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ fin z‖ ≤ B * Real.exp (-(c * ‖z.2‖))) : 0 ≤ B := by
  have h := (norm_nonneg _).trans (hB 0)
  have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
  by_contra h4
  push Not at h4
  nlinarith

/-- Local fixed point for tail data (Part A `exists_leFixedPoint`), with the velocity displacement
bound `|v(0, clamp t, z) - v_z| ≤ 1` of the characteristic. -/
theorem exists_leFixedPoint' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ ∀ fin : Phase → ℝ, IsLocalDatum' A c fin →
      ∃ (H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), IsLEClass' δ A c H₀ α f ∧
        IsVlasovCharacteristic ω f φ ∧ (∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) ∧
        ∀ t z, ‖(φ 0 (clampLE δ t) z).2 - z.2‖ ≤ 1 := by
  obtain ⟨δ, α, Cφ, hδ, hα0, hα1, hCφ, ⟨R, hR, hRδ, hRb⟩, hstep⟩ :=
    exists_leConstants' hω (A := A) hc
  refine ⟨δ, α, hδ, hα0, hα1, fun fin hfin => ?_⟩
  obtain ⟨B₁, hB₁⟩ := hfin.grad_le
  have hB0 : 0 ≤ B₁ := thpT_B_nonneg hB₁
  have hR0 : 0 ≤ R := hR.le
  have hδ0 : 0 ≤ δ := hδ.le
  set H₀ := B₁ * Real.exp (c * (Cφ + 1)) * Cφ with hH₀
  have hH0 : B₁ * Real.exp c ≤ H₀ := by
    have hexp : Real.exp c ≤ Real.exp (c * (Cφ + 1)) := Real.exp_le_exp.2 (by nlinarith)
    calc B₁ * Real.exp c ≤ B₁ * Real.exp (c * (Cφ + 1)) := mul_le_mul_of_nonneg_left hexp hB0
      _ ≤ B₁ * Real.exp (c * (Cφ + 1)) * Cφ :=
          le_mul_of_one_le_right (mul_nonneg hB0 (Real.exp_pos _).le) hCφ
  obtain ⟨R₂, L₀, -, -, hBS⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hBS α H₀ hα0 hα1
  set K₀ : NNReal := ⟨K₁, hK₁0⟩ with hK₀def
  set K : NNReal := max 1 K₀ with hKdef
  have hLipF : ∀ g, IsLEClass' δ A c H₀ α g → ∀ t,
      LipschitzWith K (vlasovField (selfField ω g) t) := by
    intro g hg
    refine lipschitzWith_vlasovField fun t => ?_
    exact lipschitzWith_of_nnNorm_fderiv_le (C := K₀)
      ((hK δ g hg t).2.2.1.differentiable one_ne_zero) fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ g hg t).2.2.2.1 x
  obtain ⟨Λ, hΛ0, hΛ⟩ := thpT_field_sub_all (c := c) (A := A) (B := B₁) hω hc hB0
  set Λ' := Λ * Real.exp (K * δ) with hΛ'
  have hΛ'0 : 0 ≤ Λ' := by positivity
  have hex : ∀ g : ℝ → Phase → ℝ, ∃ φ : ℝ → ℝ → Phase → Phase, IsLEClass' δ A c H₀ α g →
      IsVlasovCharacteristic ω g φ ∧ (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
    intro g
    by_cases hg : IsLEClass' δ A c H₀ α g
    · obtain ⟨φ, h⟩ := IsLEClass'.exists_flow' hω hc hα0 hα1 hg
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ z => z, fun h => absurd h hg⟩
  choose flowOf hflowOf using hex
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → ℝ → Phase → ℝ, F 0 = (fun _ => fin) ∧
      ∀ n, F (n + 1) = fun t z => fin (flowOf (F n) 0 (clampLE δ t) z) :=
    ⟨fun n => Nat.rec (fun _ => fin) (fun _ g => fun t z => fin (flowOf g 0 (clampLE δ t) z)) n,
      rfl, fun n => rfl⟩
  have hFcl : ∀ n, IsLEClass' δ A c H₀ α (F n) := by
    intro n
    induction n with
    | zero => rw [hF0]; exact hfin.isLEClass_const' hB₁ hα0 hα1.le hH0
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hflowOf (F n) ih
      rw [hFs]; exact hstep fin B₁ H₀ (F n) (flowOf (F n)) hfin hB₁ ih h1 h2 h3 h4
  set φ : ℕ → ℝ → ℝ → Phase → Phase := fun n => flowOf (F n) with hφdef
  have hφ : ∀ n, IsVlasovCharacteristic ω (F n) (φ n) ∧
      (∀ s t r z, φ n s t (φ n t r z) = φ n s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ n p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ n s t) volume volume := fun n => hflowOf (F n) (hFcl n)
  have hselfφ : ∀ n t z, φ n t t z = z := fun n t z => (hφ n).1.self t z
  have hERn : ∀ n r x, ‖selfField ω (F n) r x‖ ≤ R := fun n r x => hRb H₀ _ (hFcl n) r x
  -- flow differences of the iterates, at `(0, τ)` and `(τ, 0)`
  have hflow : ∀ n, (∀ t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial) → ∀ τ z, |τ| ≤ δ →
      ‖φ (n + 1) 0 τ z - φ n 0 τ z‖ ≤
        Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial) ∧
      ‖φ (n + 1) τ 0 z - φ n τ 0 z‖ ≤
        Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial) := by
    intro n hn τ z hτ
    have he : Continuous fun r : ℝ => 2 * R * (Λ' * |r|) ^ n / n.factorial := by fun_prop
    have hd : ∀ r ∈ uIcc (0 : ℝ) τ, ∀ y, ‖vlasovField (selfField ω (F (n + 1))) r y -
        vlasovField (selfField ω (F n)) r y‖ ≤ 2 * R * (Λ' * |r|) ^ n / n.factorial :=
      fun r _ y => by rw [norm_vlasovField_sub]; exact hn r y.1
    have hd' : ∀ r ∈ uIcc τ (0 : ℝ), ∀ y, ‖vlasovField (selfField ω (F (n + 1))) r y -
        vlasovField (selfField ω (F n)) r y‖ ≤ 2 * R * (Λ' * |r|) ^ n / n.factorial :=
      fun r _ y => by rw [norm_vlasovField_sub]; exact hn r y.1
    constructor
    · have h1 := timedepFlow_sub_le (hLipF _ (hFcl (n + 1)))
        ((isVlasovCharacteristic_iff ω _ _).1 (hφ (n + 1)).1)
        ((isVlasovCharacteristic_iff ω _ _).1 (hφ n).1) he (s := 0) (t := τ) hd z
      refine h1.trans ?_
      rw [intervalIntegral.integral_symm, abs_neg,
        integral_pow_abs_div_factorial (by positivity) hΛ'0 n τ]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
      rw [zero_sub, abs_neg]
      exact mul_le_mul_of_nonneg_left hτ K.2
    · have h2 := timedepFlow_sub_le (hLipF _ (hFcl (n + 1)))
        ((isVlasovCharacteristic_iff ω _ _).1 (hφ (n + 1)).1)
        ((isVlasovCharacteristic_iff ω _ _).1 (hφ n).1) he (s := τ) (t := 0) hd' z
      refine h2.trans ?_
      rw [integral_pow_abs_div_factorial (by positivity) hΛ'0 n τ]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left hτ K.2
  -- the Volterra majorants of the field differences
  have hD : ∀ n t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
      intro t x
      have e1 := hERn 1 t x
      have e2 := hERn 0 t x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc _ ≤ ‖selfField ω (F (0 + 1)) t x‖ + ‖selfField ω (F 0) t x‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    | succ n ih =>
      intro t x
      have hfl := hflow n ih
      have hτ := abs_clampLE_le hδ0 t
      have h1 : IsLEClass' δ A c H₀ α (fun t z => fin (φ (n + 1) 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1 + 1); rwa [hFs] at this
      have h2 : IsLEClass' δ A c H₀ α (fun t z => fin (φ n 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1); rwa [hFs] at this
      have := hΛ fin δ H₀ α (fun τ z => φ (n + 1) 0 τ z) (fun τ z => φ n 0 τ z)
        (fun τ z => φ (n + 1) τ 0 z) (fun τ z => φ n τ 0 z) t
        (Real.exp (K * δ) * (2 * R * Λ' ^ n * |clampLE δ t| ^ (n + 1) / (n + 1).factorial))
        hδ0 hfin hB₁ hα0 hα1 h1 h2
        (fun τ => ⟨(hφ (n + 1)).2.2.2 0 τ, (hφ n).2.2.2 0 τ, (hφ (n + 1)).2.2.2 τ 0,
          (hφ n).2.2.2 τ 0⟩)
        (fun τ => ⟨fun y => thpT_flow_inv (hφ (n + 1)).2.1 (hselfφ (n + 1)) 0 τ y,
          fun z => thpT_flow_inv (hφ (n + 1)).2.1 (hselfφ (n + 1)) τ 0 z,
          fun y => thpT_flow_inv (hφ n).2.1 (hselfφ n) 0 τ y,
          fun z => thpT_flow_inv (hφ n).2.1 (hselfφ n) τ 0 z⟩)
        (fun τ hτ' z => ⟨thpT_vel_le (hφ (n + 1)).1 (hERn (n + 1)) hR0 hRδ τ hτ' z,
          thpT_vel_le (hφ n).1 (hERn n) hR0 hRδ τ hτ' z⟩)
        (by positivity) (fun z => (hfl (clampLE δ t) z hτ.1).1)
        (fun y => (hfl (clampLE δ t) y hτ.1).2) x
      have e1 : F (n + 1 + 1) = fun t z => fin (φ (n + 1) 0 (clampLE δ t) z) := hFs (n + 1)
      have e2 : F (n + 1) = fun t z => fin (φ n 0 (clampLE δ t) z) := hFs n
      rw [e1, e2]
      refine this.trans ?_
      have hp : |clampLE δ t| ^ (n + 1) ≤ |t| ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.2 _
      calc Λ * (Real.exp (K * δ) * (2 * R * Λ' ^ n * |clampLE δ t| ^ (n + 1) /
              (n + 1).factorial))
          = 2 * R * Λ' ^ (n + 1) * |clampLE δ t| ^ (n + 1) / (n + 1).factorial := by
            rw [hΛ', pow_succ]; ring
        _ ≤ 2 * R * Λ' ^ (n + 1) * |t| ^ (n + 1) / (n + 1).factorial := by gcongr
        _ = 2 * R * (Λ' * |t|) ^ (n + 1) / (n + 1).factorial := by rw [mul_pow]; ring
  -- the maps `ψⁿ τ = φⁿ_{0, clamp τ}` and `χⁿ τ = φⁿ_{clamp τ, 0}` converge uniformly
  set ψ : ℕ → ℝ → Phase → Phase := fun n τ z => φ n 0 (clampLE δ τ) z with hψdef
  set χ : ℕ → ℝ → Phase → Phase := fun n τ z => φ n (clampLE δ τ) 0 z with hχdef
  set u : ℕ → ℝ := fun n =>
    Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial) with hu
  have hdu : ∀ n (p : ℝ × Phase), ‖ψ (n + 1) p.1 p.2 - ψ n p.1 p.2‖ ≤ u n ∧
      ‖χ (n + 1) p.1 p.2 - χ n p.1 p.2‖ ≤ u n := by
    intro n p
    have hτ := abs_clampLE_le hδ0 p.1
    have hfl := hflow n (hD n) (clampLE δ p.1) p.2 hτ.1
    have hp : |clampLE δ p.1| ^ (n + 1) ≤ δ ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.1 _
    have hu' : Real.exp (K * δ) * (2 * R * Λ' ^ n * |clampLE δ p.1| ^ (n + 1) /
        (n + 1).factorial) ≤ u n := by
      simp only [hu]; gcongr
    exact ⟨hfl.1.trans hu', hfl.2.trans hu'⟩
  have hsum : Summable u := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (Λ' * δ)).mul_left (Real.exp (K * δ) * (2 * R * δ)))
    simp only [hu]
    have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial)
        = Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / (n + 1).factorial) := by
          rw [pow_succ]; ring
      _ ≤ Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / n.factorial) := by gcongr
      _ = Real.exp (K * δ) * (2 * R * δ) * ((Λ' * δ) ^ n / n.factorial) := by
          rw [mul_pow Λ' δ n]
  set Ψ : ℝ → Phase → Phase := fun τ z => ψ 0 τ z + ∑' n, (ψ (n + 1) τ z - ψ n τ z) with hΨdef
  set X : ℝ → Phase → Phase := fun τ z => χ 0 τ z + ∑' n, (χ (n + 1) τ z - χ n τ z) with hXdef
  have hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2)
      atTop := thpT_unif_limit hsum (fun n p => (hdu n p).1)
  have hlim' : TendstoUniformly (fun n (p : ℝ × Phase) => χ n p.1 p.2) (fun p => X p.1 p.2)
      atTop := thpT_unif_limit hsum (fun n p => (hdu n p).2)
  have hψF : ∀ n, (fun t z => fin (ψ n (clampLE δ t) z)) = F (n + 1) := by
    intro n
    rw [hFs n]
    funext t z
    simp only [hψdef, hφdef, clampLE_clampLE]
  have hcl : ∀ n, IsLEClass' δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)) := fun n => by
    rw [hψF n]; exact hFcl (n + 1)
  have hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2) := fun n =>
    (hφ n).2.2.1.comp (continuous_const.prodMk
      (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd))
  have hχc : ∀ n, Continuous (fun p : ℝ × Phase => χ n p.1 p.2) := fun n =>
    (hφ n).2.2.1.comp (((continuous_clampLE δ).comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd))
  have hinv : ∀ n τ z, χ n τ (ψ n τ z) = z ∧ ψ n τ (χ n τ z) = z := fun n τ z =>
    ⟨thpT_flow_inv (hφ n).2.1 (hselfφ n) (clampLE δ τ) 0 z,
      thpT_flow_inv (hφ n).2.1 (hselfφ n) 0 (clampLE δ τ) z⟩
  have hmp : ∀ n τ, MeasurePreserving (ψ n τ) volume volume ∧
      MeasurePreserving (χ n τ) volume volume := fun n τ =>
    ⟨(hφ n).2.2.2 0 (clampLE δ τ), (hφ n).2.2.2 (clampLE δ τ) 0⟩
  have hdispN : ∀ n τ z, ‖(ψ n τ z).2 - z.2‖ ≤ 1 := fun n τ z =>
    thpT_vel_le (hφ n).1 (hERn n) hR0 hRδ (clampLE δ τ) (abs_clampLE_le hδ0 τ).1 z
  obtain ⟨hfcl, hMPall⟩ := IsLEClass'.of_tendstoUniformly' hfin hcl hψc hχc hinv hmp hdispN
    hlim hlim'
  obtain ⟨φL, hφL, -, -, -⟩ := IsLEClass'.exists_flow' hω hc hα0 hα1 hfcl
  refine ⟨H₀, fun t z => fin (Ψ (clampLE δ t) z), φL, hfcl, hφL, fun t z => ?_,
    fun t z => thpT_vel_le hφL (fun r x => hRb H₀ _ hfcl r x) hR0 hRδ (clampLE δ t)
      (abs_clampLE_le hδ0 t).1 z⟩
  suffices h : Ψ (clampLE δ t) z = φL 0 (clampLE δ t) z from congrArg fin h
  have hττ : clampLE δ (clampLE δ t) = clampLE δ t := clampLE_clampLE δ t
  have hτ : |clampLE δ t| ≤ δ := (abs_clampLE_le hδ0 t).1
  set τ := clampLE δ t with hτdef
  set C := Real.exp (K * δ) * (δ * Λ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  set ε' := ε / (C + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hlim) ε' hε'0)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hlim') ε' hε'0)
  obtain ⟨N, hN1N, hN2N⟩ : ∃ N, N1 ≤ N ∧ N2 ≤ N :=
    ⟨max N1 N2, le_max_left _ _, le_max_right _ _⟩
  have hE : ∀ r x, ‖selfField ω (fun t z => fin (Ψ (clampLE δ t) z)) r x -
      selfField ω (F (N + 1)) r x‖ ≤ Λ * ε' := by
    intro r x
    have := hΛ fin δ H₀ α Ψ (ψ N) X (χ N) r ε' hδ0 hfin hB₁ hα0 hα1 hfcl (hcl N)
      (fun τ => ⟨(hMPall τ).1, (hmp N τ).1, (hMPall τ).2.1, (hmp N τ).2⟩)
      (fun τ => ⟨(hMPall τ).2.2.2.1, (hMPall τ).2.2.1, fun y => (hinv N τ y).2,
        fun z => (hinv N τ z).1⟩)
      (fun τ _ z => ⟨(hMPall τ).2.2.2.2 z, hdispN N τ z⟩)
      hε'0.le (fun z => by rw [← dist_eq_norm]; exact (hN1 N hN1N (clampLE δ r, z)).le)
      (fun y => by rw [← dist_eq_norm]; exact (hN2 N hN2N (clampLE δ r, y)).le) x
    rwa [hψF N] at this
  have hfl : ‖φL 0 τ z - φ (N + 1) 0 τ z‖ ≤ C * ε' := by
    have := timedepFlow_sub_le (hLipF _ hfcl) ((isVlasovCharacteristic_iff ω _ _).1 hφL)
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ (N + 1)).1) (e := fun _ => Λ * ε')
      continuous_const (s := 0) (t := τ)
      (fun r _ y => by rw [norm_vlasovField_sub]; exact hE r y.1) z
    refine this.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, abs_neg, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ Λ * ε')]
    calc Real.exp (K * |τ|) * (|τ| * (Λ * ε')) ≤ Real.exp (K * δ) * (δ * (Λ * ε')) := by
          gcongr
      _ = C * ε' := by rw [hC]; ring
  have h2 : dist (Ψ τ z) (ψ (N + 1) τ z) < ε' :=
    hN1 (N + 1) (le_trans hN1N (Nat.le_succ N)) (τ, z)
  have h3 : ψ (N + 1) τ z = φ (N + 1) 0 τ z := by simp only [hψdef, hττ]
  calc dist (Ψ τ z) (φL 0 τ z) ≤ dist (Ψ τ z) (ψ (N + 1) τ z) +
        dist (ψ (N + 1) τ z) (φL 0 τ z) := dist_triangle _ _ _
    _ ≤ ε' + C * ε' := by
        refine add_le_add h2.le ?_
        rw [h3, dist_eq_norm, norm_sub_rev]; exact hfl
    _ = ε := by rw [hε']; field_simp; ring

end CoulombCutoff.Thp
