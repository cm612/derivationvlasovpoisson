module
public import CoulombCutoff.Infra.VP.LocalIteration

@[expose] public section
namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- Expose the actual Picard approximants and a single summable majorant
for each fixed initial envelope and gradient bound, before the datum
is chosen. This is the parameter-independent convergence statement
needed by the nonlinear parameter-jet analysis. -/
theorem w1_exists_leFixedPoint_picard_data {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α Cφ : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ 1 ≤ Cφ ∧
      ∀ B₁ : ℝ,∃ u : ℕ→ℝ,Summable u ∧ (∀ n,0≤u n) ∧
      ∀ fin : Phase → ℝ, IsLocalDatum A c fin →
      (∀ z, ‖fderiv ℝ (fun z=>Real.log (fin z)) z‖≤B₁) →
      ∃ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
        (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase) (Ψ : ℝ→Phase→Phase),
        IsLEClass δ A c (B₁*Cφ) α f ∧ IsVlasovCharacteristic ω f φ ∧
        (∀ t z, f t z = fin (Ψ (clampLE δ t) z)) ∧
        (∀ t z, Ψ (clampLE δ t) z = φ 0 (clampLE δ t) z) ∧
        F 0 = (fun _=>fin) ∧
        (∀ n,F (n+1) = fun t z=>fin (φn n 0 (clampLE δ t) z)) ∧
        (∀ n,IsLEClass δ A c (B₁*Cφ) α (F n)) ∧
        (∀ n,IsVlasovCharacteristic ω (F n) (φn n)) ∧
        (∀ n (p : ℝ×Phase),‖φn (n+1) 0 (clampLE δ p.1) p.2-φn n 0 (clampLE δ p.1) p.2‖≤u n) ∧
        TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE δ p.1) p.2)
          (fun p=>Ψ p.1 p.2) atTop := by
  obtain ⟨δ, α, Cφ, hδ, hα0, hα1, hCφ, hstep⟩ := exists_leConstants hω (A := A) hc
  refine ⟨δ, α, Cφ, hδ, hα0, hα1, hCφ, fun B₁ => ?_⟩
  set H₀ := B₁ * Cφ with hH₀
  obtain ⟨R, L₀, hR, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  obtain ⟨Λ, hΛ0, hΛ⟩ := selfField_sub_le_of_flow_sub hω (A := A) hc B₁
  set K₀ : NNReal := ⟨K₁, hK₁0⟩ with hK₀def
  set K : NNReal := max 1 K₀ with hKdef
  have hLipF : ∀ g, IsLEClass δ A c H₀ α g → ∀ t,
      LipschitzWith K (vlasovField (selfField ω g) t) := by
    intro g hg
    refine lipschitzWith_vlasovField fun t => ?_
    exact lipschitzWith_of_nnNorm_fderiv_le (C := K₀)
      ((hK δ g hg t).2.2.1.differentiable one_ne_zero) fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ g hg t).2.2.2.1 x
  set Λ' := Λ * Real.exp (K * δ) with hΛ'
  have hΛ'0 : 0 ≤ Λ' := by positivity
  set u : ℕ → ℝ := fun n =>
    Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial) with hu
  have hsum : Summable u := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (Λ' * δ)).mul_left (Real.exp (K * δ) * (2 * R * δ)))
    simp only [hu]
    have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
    have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.exp (K * δ) * (2 * R * Λ' ^ n * δ ^ (n + 1) / (n + 1).factorial)
        = Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / (n + 1).factorial) := by
          rw [pow_succ]; ring
      _ ≤ Real.exp (K * δ) * (2 * R * δ) * (Λ' ^ n * δ ^ n / n.factorial) := by gcongr
      _ = Real.exp (K * δ) * (2 * R * δ) * ((Λ' * δ) ^ n / n.factorial) := by
          rw [mul_pow Λ' δ n]
  refine ⟨u,hsum,fun n=>by positivity,fun fin hfin hB₁=>?_⟩
  -- flows of class members
  have hex : ∀ g : ℝ → Phase → ℝ, ∃ φ : ℝ → ℝ → Phase → Phase, IsLEClass δ A c H₀ α g →
      IsVlasovCharacteristic ω g φ ∧ (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
    intro g
    by_cases hg : IsLEClass δ A c H₀ α g
    · obtain ⟨φ, h⟩ := IsLEClass.exists_flow hω hc hα0 hα1 hg
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ z => z, fun h => absurd h hg⟩
  choose flowOf hflowOf using hex
  -- the iterates `F (n + 1) = f_in ∘ φⁿ_{0, clamp t}`
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → ℝ → Phase → ℝ, F 0 = (fun _ => fin) ∧
      ∀ n, F (n + 1) = fun t z => fin (flowOf (F n) 0 (clampLE δ t) z) :=
    ⟨fun n => Nat.rec (fun _ => fin) (fun _ g => fun t z => fin (flowOf g 0 (clampLE δ t) z)) n,
      rfl, fun n => rfl⟩
  have hFcl : ∀ n, IsLEClass δ A c H₀ α (F n) := by
    intro n
    induction n with
    | zero => rw [hF0]; exact hfin.isLEClass_const hB₁ hα0 hα1.le hCφ
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hflowOf (F n) ih
      rw [hFs]; exact hstep fin B₁ H₀ (F n) (flowOf (F n)) hfin hB₁ ih h1 h2 h3 h4
  set φ : ℕ → ℝ → ℝ → Phase → Phase := fun n => flowOf (F n) with hφdef
  have hφ : ∀ n, IsVlasovCharacteristic ω (F n) (φ n) ∧
      (∀ s t r z, φ n s t (φ n t r z) = φ n s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ n p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ n s t) volume volume := fun n => hflowOf (F n) (hFcl n)
  have hR0 : 0 ≤ R := hR.le
  -- flow difference from a Volterra bound on the field difference
  have hflow : ∀ n, (∀ t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial) → ∀ τ z, |τ| ≤ δ →
      ‖φ (n + 1) 0 τ z - φ n 0 τ z‖ ≤
        Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial) := by
    intro n hn τ z hτ
    have he : Continuous fun r : ℝ => 2 * R * (Λ' * |r|) ^ n / n.factorial := by fun_prop
    have := timedepFlow_sub_le (hLipF _ (hFcl (n + 1)))
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ (n + 1)).1)
      ((isVlasovCharacteristic_iff ω _ _).1 (hφ n).1) he (s := 0) (t := τ)
      (fun r _ y => by rw [norm_vlasovField_sub]; exact hn r y.1) z
    refine this.trans ?_
    rw [intervalIntegral.integral_symm, abs_neg,
      integral_pow_abs_div_factorial (by positivity) hΛ'0 n τ]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    rw [zero_sub, abs_neg]
    exact mul_le_mul_of_nonneg_left hτ K.2
  -- the Volterra majorants of the field differences
  have hD : ∀ n t x, ‖selfField ω (F (n + 1)) t x - selfField ω (F n) t x‖ ≤
      2 * R * (Λ' * |t|) ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
      intro t x
      have e1 := (hK δ _ (hFcl 1) t).1 x
      have e2 := (hK δ _ (hFcl 0) t).1 x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      calc _ ≤ ‖selfField ω (F (0 + 1)) t x‖ + ‖selfField ω (F 0) t x‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    | succ n ih =>
      intro t x
      have hfl := hflow n ih
      have hτ := abs_clampLE_le hδ.le t
      set τ := clampLE δ t with hτdef
      have h1 : IsLEClass δ A c H₀ α (fun t z => fin (φ (n + 1) 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1 + 1); rwa [hFs] at this
      have h2 : IsLEClass δ A c H₀ α (fun t z => fin (φ n 0 (clampLE δ t) z)) := by
        have := hFcl (n + 1); rwa [hFs] at this
      have := hΛ fin δ H₀ α (fun τ z => φ (n + 1) 0 τ z) (fun τ z => φ n 0 τ z) t
        (Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial))
        hfin hB₁ hα0 hα1 h1 h2 (fun z => hfl τ z hτ.1) x
      have e1 : F (n + 1 + 1) = fun t z => fin (φ (n + 1) 0 (clampLE δ t) z) := hFs (n + 1)
      have e2 : F (n + 1) = fun t z => fin (φ n 0 (clampLE δ t) z) := hFs n
      rw [e1, e2]
      refine this.trans ?_
      have hp : |τ| ^ (n + 1) ≤ |t| ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.2 _
      calc Λ * (Real.exp (K * δ) * (2 * R * Λ' ^ n * |τ| ^ (n + 1) / (n + 1).factorial))
          = 2 * R * Λ' ^ (n + 1) * |τ| ^ (n + 1) / (n + 1).factorial := by
            rw [hΛ', pow_succ]; ring
        _ ≤ 2 * R * Λ' ^ (n + 1) * |t| ^ (n + 1) / (n + 1).factorial := by gcongr
        _ = 2 * R * (Λ' * |t|) ^ (n + 1) / (n + 1).factorial := by rw [mul_pow]; ring
  -- the maps `ψₙ τ = φⁿ_{0, clamp τ}` converge uniformly
  set ψ : ℕ → ℝ → Phase → Phase := fun n τ z => φ n 0 (clampLE δ τ) z with hψdef
  have hdu : ∀ n (p : ℝ × Phase), ‖ψ (n + 1) p.1 p.2 - ψ n p.1 p.2‖ ≤ u n := by
    intro n p
    have hτ := abs_clampLE_le hδ.le p.1
    refine (hflow n (hD n) _ p.2 hτ.1).trans ?_
    have hp : |clampLE δ p.1| ^ (n + 1) ≤ δ ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hτ.1 _
    simp only [hu]
    gcongr
  set Ψ : ℝ → Phase → Phase := fun τ z =>
    ψ 0 τ z + ∑' n, (ψ (n + 1) τ z - ψ n τ z) with hΨdef
  have hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2)
      atTop := by
    have h := tendstoUniformly_tsum_nat hsum hdu
    rw [Metric.tendstoUniformly_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with N hN p
    have e : ψ N p.1 p.2 = ψ 0 p.1 p.2 +
        ∑ n ∈ Finset.range N, (ψ (n + 1) p.1 p.2 - ψ n p.1 p.2) := by
      rw [Finset.sum_range_sub (fun n => ψ n p.1 p.2) N]; abel
    rw [e, hΨdef]
    simp only
    rw [dist_add_left]
    exact hN p
  -- the limit `f = f_in ∘ Ψ` is in the class
  have hψF : ∀ n, (fun t z => fin (ψ n (clampLE δ t) z)) = F (n + 1) := by
    intro n
    rw [hFs n]
    funext t z
    simp only [hψdef, hφdef, clampLE_clampLE]
  have hcl : ∀ n, IsLEClass δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)) := fun n => by
    rw [hψF n]; exact hFcl (n + 1)
  have hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2) := fun n =>
    (hφ n).2.2.1.comp (continuous_const.prodMk
      (((continuous_clampLE δ).comp continuous_fst).prodMk continuous_snd))
  have hfcl := IsLEClass.of_tendstoUniformly hfin hB₁ hcl hψc hlim
  obtain ⟨φL, hφL, -, -, -⟩ := IsLEClass.exists_flow hω hc hα0 hα1 hfcl
  refine ⟨fun t z => fin (Ψ (clampLE δ t) z), φL, F, φ, Ψ, hfcl, hφL,
    fun _ _=>rfl, fun t z=>?_, hF0,hFs,hFcl,fun n=>(hφ n).1,hdu,hlim⟩
  -- `Ψ τ = φ_{0, τ}` for the flow `φ` of the limit
  set τ := clampLE δ t with hτdef
  have hττ : clampLE δ τ = τ := clampLE_clampLE δ t
  have hτ := (abs_clampLE_le hδ.le t).1
  set C := Real.exp (K * δ) * (δ * Λ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  set ε' := ε / (C + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hlim) ε' hε'0)
  -- field difference `E[f] - E[F (N + 1)]` (`selfField_sub_le_of_flow_sub`)
  have hE : ∀ r x, ‖selfField ω (fun t z => fin (Ψ (clampLE δ t) z)) r x -
      selfField ω (F (N + 1)) r x‖ ≤ Λ * ε' := by
    intro r x
    have := hΛ fin δ H₀ α Ψ (ψ N) r ε' hfin hB₁ hα0 hα1 hfcl (hcl N)
      (fun z => by rw [← dist_eq_norm]; exact (hN N le_rfl (clampLE δ r, z)).le) x
    rwa [hψF N] at this
  -- flow difference (`timedepFlow_sub_le` with a constant majorant)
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
  have h2 : dist (Ψ τ z) (ψ (N + 1) τ z) < ε' := hN (N + 1) (Nat.le_succ N) (τ, z)
  have h3 : ψ (N + 1) τ z = φ (N + 1) 0 τ z := by simp only [hψdef, hττ]
  calc dist (Ψ τ z) (φL 0 τ z) ≤ dist (Ψ τ z) (ψ (N + 1) τ z) + dist (ψ (N + 1) τ z) (φL 0 τ z) :=
        dist_triangle _ _ _
    _ ≤ ε' + C * ε' := by
        refine add_le_add h2.le ?_
        rw [h3, dist_eq_norm, norm_sub_rev]; exact hfl
    _ = ε := by rw [hε']; field_simp; ring

end CoulombCutoff
