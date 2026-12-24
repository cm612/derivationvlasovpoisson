import RepulsiveChaos.Final.Main

/-!
# FINAL-PROOFS (blueprint): statements only

Lemma statements for the 4 open theorems of `Final/Main.lean` and for the open theorems of `Setting/Law.lean`
(`repulsive_main`, `repulsive_main_extended`, `repulsive_example`, `linear_core_residence`).
Every `sorry` is a statement to be proved by a writer (each lemma under 150 proof lines).
Definitions are the library ones.  `_assembly` statements restate the library theorem exactly.
-/

namespace RepulsiveChaos.FinalProofs

open MeasureTheory InformationTheory Set Classical
open scoped ENNReal

/-! ## Part FA. `likelihood_stop_removed` (E1) -/

section PartFA

/-- (FA1) Linearity of the centred score sum in the kernel, for the split `core = near + (core - near)` (definition of `nearForce`; both pieces are bounded measurable).
`centredScore` is built by integrating `K` against `markLaw f t`, so the identity holds term by term; integrability of `K (x - z.1)` against `markLaw` follows from boundedness of the two pieces (`pc_coreForce_data`, `radialForce` bounded by `core⁻²`).  [~40 lines] -/
theorem scoreSum_core_split {T pad Cd cd δ σ : ℝ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (Z : Config N) :
    scoreSum f (coreForce (coreRadius δ N) σ) t Z =
      scoreSum f (nearForce χ δ σ N) t Z +
        scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) t Z := by
  sorry

/-- (FA2) Integral formula of the likelihood (F4 `likelihood_identity` + FTC): for `Z ∈ goodInitial`, `t ∈ [0,T]`, if the near and exterior score sums are integrable on `[0,t]` along the flow, then
`|likelihood t Z - (∫_0^t near + ∫_0^t ext)| ≤ B0 t`, `B0` the bias constant of `likelihood_identity` (item 3: `|likelihoodRate - scoreSum core| ≤ B0`).
Needs: `likelihood δ σ f · Z` is `C¹`-in-time with derivative `likelihoodRate t (flow t Z)` (`HasDerivAt` on `Icc 0 T`), `likelihood 0 = 0`, measurability of the derivative (`measurable_deriv`), `FA1` for the split, `integral_eq_of_hasDerivAt` after writing `rate = near + ext + bias` with bounded measurable `bias`.  [~110 lines, [R] for integrability bookkeeping] -/
theorem likelihood_integral_formula (δ σ T pad C c : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ χ : ℝ → ℝ, RadialCutoff χ → ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ N : ℕ, 1 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 T,
        IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
          (particleFlow δ σ u Z)) (Icc 0 t) volume →
        |likelihood δ σ f t Z-((∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z))+
          ∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
            (particleFlow δ σ u Z))| ≤ B0*t := by
  sorry

/-- (FA3) Polynomial Lipschitz bound in time (interpolation to the preceding mesh node): `likelihoodRate_norm_le` gives `|rate| ≤ N C (1+C) core⁻²`, and `core⁻² = N^{4/3-2δ} ≤ N^{4/3}`; so `|L t - L s| ≤ L0 N³ |t-s|`.
With the mesh of `stop_grid` (spacing `N⁻⁴`) the interpolation error is `≤ L0/N`.  [~40 lines] -/
theorem likelihood_lipschitz (δ σ T pad C c : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f → ∀ N : ℕ, 1 ≤ N →
      ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |likelihood δ σ f t Z-likelihood δ σ f s Z| ≤ L0*(N:ℝ)^3*|t-s| := by
  sorry

/-- (FA4) Integral Gronwall inequality for a continuous nonnegative function (elementary; check Mathlib `gronwallBound` / `le_gronwallBound_of_liminf_deriv_right_le` first):
`h t ≤ a + b ∫_0^t h` on `[0,τ]` implies `h t ≤ a e^{b t}`.  [~50 lines] -/
theorem gronwall_integral (h : ℝ → ℝ) (τ a b : ℝ) (hc : ContinuousOn h (Icc 0 τ)) (hnn : ∀ t ∈ Icc 0 τ, 0 ≤ h t)
    (hb : 0 ≤ b) (hineq : ∀ t ∈ Icc 0 τ, h t ≤ a+b*∫ u in Icc 0 t, h u) :
    ∀ t ∈ Icc 0 τ, h t ≤ a*Real.exp (b*t) := by
  sorry

/-- (FA5) Abstract stop argument (deterministic, no probability): let `g` be continuous on `[0,T]` with `g 0 = 0`, `τ ∈ [0,T]` with `τ < T → g τ = B p` and `g ≤ B p` on `[0,τ]` (the stopping time facts), and suppose
`|g t| ≤ a p + C ∫_0^t max 0 (g u)` for `t ∈ [0,τ]`.  If `B > A := a (1 + C T) e^{C T}` then `τ = T` and `|g t| ≤ A p` for all `t ∈ [0,T]`.
(Gronwall on `h = max 0 g` gives `h ≤ a p e^{Ct}`, then `|g| ≤ a p + C T a p e^{CT} ≤ A p`; at `τ` this contradicts `g τ = B p` unless `τ = T`.)  [~60 lines] -/
theorem abstract_stop_bound (g : ℝ → ℝ) (T τ p a C B : ℝ) (hT : 0 ≤ T) (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hg : ContinuousOn g (Icc 0 T)) (hτ : τ ∈ Icc 0 T) (hstop : τ < T → g τ = B*p)
    (hineq : ∀ t ∈ Icc 0 τ, |g t| ≤ a*p+C*∫ u in Icc 0 t, max 0 (g u)) (hB : a*(1+C*T)*Real.exp (C*T) < B) :
    τ = T ∧ ∀ t ∈ Icc 0 T, |g t| ≤ a*(1+C*T)*Real.exp (C*T)*p := by
  sorry

/-- (FA6) Deterministic combination of the tests at a good `Z`, up to the stop `τ`: given (i) the exterior bound for `t ≤ τ` (`exterior_integral`), (ii) the near bound `|∫_0^s near| ≤ 2 p N^{-γ}` and integrability at mesh nodes `s ≤ τ`
(`inner_primitive_comparison` + `large_work_test`), (iii) the mesh property of `stop_grid`, (iv) `FA2`, `FA3`, then for every `t ∈ [0,τ]`:
`|likelihood t Z| ≤ a p + C ∫_0^t max 0 (likelihood u Z)` with `a := 3 + C T` (`B0 T ≤ p`, `C_B p N^{-γ} ≤ p`, interpolation `≤ 1 ≤ p` for `N ≥ N₀`; `∫_0^{s} ≤ ∫_0^t` for `s ≤ t` as the integrand is nonnegative; `C ∫ envelope = C T p + C ∫ L⁺`).
The statement is the inequality of `abstract_stop_bound` with all the test hypotheses as premises.  [~100 lines, [R]] -/
theorem stopped_integral_inequality (δ σ T pad Cd cd Cext B0 L0 : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (CB γ : ℝ) (hCB : 0 < CB) (hγ : 0 < γ) (hCext : 0 ≤ Cext) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ χ : ℝ → ℝ, RadialCutoff χ → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ τ ∈ Icc 0 T,
      ∀ mesh : Finset ℝ, (∀ t ∈ mesh, t ∈ Icc 0 T) → (∀ t ∈ Icc 0 T, ∃ s ∈ mesh, s ≤ t ∧ t-s ≤ 1/(N:ℝ)^4) →
      (∀ t ∈ Icc 0 τ, IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
          (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
        |∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u (particleFlow δ σ u Z)| ≤
          CB*likelihoodScale δ N*(N:ℝ)^(-γ)+Cext*(∫ u in Icc 0 t, likelihoodEnvelope δ σ f Z u)) →
      (∀ s ∈ mesh, s ≤ τ → IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 s) volume ∧
        |∫ u in Icc 0 s, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)| ≤ likelihoodScale δ N*(N:ℝ)^(-γ)) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, |likelihood δ σ f t Z-likelihood δ σ f s Z| ≤ L0*(N:ℝ)^3*|t-s|) →
      (∀ χ' : ℝ → ℝ, RadialCutoff χ' → ∀ t ∈ Icc 0 T, IntegrableOn (fun u => scoreSum f (nearForce χ' δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ' δ σ N x) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        |likelihood δ σ f t Z-((∫ u in Icc 0 t, scoreSum f (nearForce χ' δ σ N) u (particleFlow δ σ u Z))+
          ∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ' δ σ N x) u (particleFlow δ σ u Z))| ≤ B0*t) →
      ∀ t ∈ Icc 0 τ, |likelihood δ σ f t Z| ≤
        (3+Cext*T)*likelihoodScale δ N+Cext*∫ u in Icc 0 t, max 0 (likelihood δ σ f u Z) := by
  sorry

/-- (FA7) Measurability of `likelihoodBad`: `likelihoodBad = ⋃_{t ∈ Icc 0 T ∩ ℚ} {C p < |L t|}` because `t ↦ L t Z` is continuous on `Icc 0 T` (`stop_likelihood_regular`) and the set `{t | C p < |L t Z|}` is relatively open in `Icc 0 T` (`T > 0`);
each slice is measurable by the joint measurable version `L` of `stop_likelihood_regular`.  [~40 lines] -/
theorem likelihoodBad_measurable (δ σ T pad Cd cd C : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet (likelihoodBad (N := N) δ σ T C f) := by
  sorry

/-- (FA8) Existence of the reference flow as a `TransportsReference` witness (wrapper of `referenceFlow_exists`: `⟨φ, hφ, fun t ht s hs => (hm s hs t ht).2⟩`).  [~10 lines] -/
theorem transportsReference_exists {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ := by
  sorry

/-- (FA9) Assembly of `likelihood_stop_removed` (statement copied).  Order of constants (no circularity, checked in md section 2):
`χ` from `radialCutoff_exists`; `Cext` from `exterior_integral`; `B0` from `FA2`; `L0` from `FA3`; `A := (3+Cext T)(1+Cext T)e^{Cext T}` (independent of `B`); `B := A+1`;
then `exterior_integral` at `B` gives `C_B c_B γ N₀`; `inner_primitive_comparison` gives the tuning (before `B`) and, at `B` and `meshPower := 5`, `C_i c_i γ_i`; `large_work_test` at `(B, Csize := C_i, meshPower := 5, tuning)` gives `C_l c_l γ_l`;
`stop_grid` supplies the mesh (`card ≤ N⁵`, spacing `N⁻⁴`), `outer_sampleGood_inter` intersects the three good sets (`G ⊆ goodInitial`), `transportsReference_exists` gives `φ`.
On `G`: `stopped_integral_inequality` + `abstract_stop_bound` (with `stopTime_facts`: continuity, `τ < T → L τ = B p`, `L ≤ B p` up to `τ`) give `τ = T` and `|L t| ≤ A p` on `[0,T]`; `C := max (A) (C_B + C_i + C_l)`, `c := min …`, `likelihoodBad δ σ T C f ⊆ Gᶜ`, measurability by `FA7`.  [~80 lines] -/
theorem likelihood_stop_removed_assembly (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N)) := by
  sorry

end PartFA

/-! ## Part FB. `entropy_likelihood_identity` (E1) -/

section PartFB

/-- (FB1) The likelihood is integrable for the initial product law (`F4`: `|L| ≤ B N core⁻² t` on `[0,T]`, bounded; measurable by `stop_likelihood_regular`; `productLaw f 0 N` is a probability measure by `markLaw_facts`).  [~30 lines] -/
theorem likelihood_integrable (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, Integrable (likelihood δ σ f t) (productLaw f 0 N) := by
  sorry

/-- (FB2) Ratio density: for `t ∈ [0,T]` there is `g : Config N → ℝ`, measurable, STRICTLY positive, with `∫⁻ ofReal g ∂(productLaw f t N) = 1`, `particleLaw δ σ f t = (productLaw f t N).withDensity (ofReal ∘ g)` and `log (g (particleFlow δ σ t Z)) = likelihood δ σ f t Z` for `Z ∈ goodInitial`.
Take `g Z = particleDensity Z / referenceDensity f t Z` on `goodInitial` and `1` off it (a null set, `goodInitial_characterize`); `DensityVersion` (`particleLaw_density`) gives the density of `particleLaw` w.r.t. volume and `productLaw f t N = volume.withDensity (∏ f t (Z i))` (`Measure.pi_withDensity`-type lemma of Part A `Setting/Densities`), positivity of `f t` (`RepulsiveData.positive`).  [~110 lines, [R]] -/
theorem particleLaw_ratio_density (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ g : Config N → ℝ, Measurable g ∧ (∀ Z, 0 < g Z) ∧ ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) = 1 ∧
      particleLaw (N := N) δ σ f t = (productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z)) ∧
      ∀ Z ∈ goodInitial δ σ, Real.log (g (particleFlow δ σ t Z)) = likelihood δ σ f t Z := by
  sorry

/-- (FB3) Change of variables: `∫ log g ∂(particleLaw t) = ∫ likelihood t ∂(productLaw f 0 N)` (`integral_map` with the measurable `particleFlow t`; `particleLaw = (productLaw f 0 N).map (particleFlow t)` by definition; equality `log g ∘ flow = likelihood` holds `productLaw f 0 N`-a.e. since `goodInitial` is conull for the volume and `productLaw f 0 N ≪ volume`),
and `log g` is integrable for `particleLaw t` iff `likelihood t` is for `productLaw f 0 N` (`integrable_map_measure`).  [~50 lines] -/
theorem integral_log_ratio_eq (δ σ T pad Cd cd : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (g : Config N → ℝ) (hg : Measurable g) (hgl : ∀ Z ∈ goodInitial δ σ, Real.log (g (particleFlow δ σ t Z)) = likelihood δ σ f t Z) :
    Integrable (fun Z => Real.log (g Z)) (particleLaw (N := N) δ σ f t) ∧
      ∫ Z, Real.log (g Z) ∂(particleLaw (N := N) δ σ f t) = ∫ Z, likelihood δ σ f t Z ∂(productLaw f 0 N) := by
  sorry

/-- (FB4) Assembly of `entropy_likelihood_identity` (statement copied): FB1, FB2 and `CoulombCutoff.klDiv_withDensity_eq_integral_log` (Part A, `Infra/Probability/Entropy.lean`; `ν = productLaw f t N`, a probability measure by `markLaw_facts`), then FB3.  [~40 lines] -/
theorem entropy_likelihood_identity_assembly {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T,
      Integrable (likelihood δ σ f t) (productLaw f 0 N) ∧
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) =
        ENNReal.ofReal (∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N) := by
  sorry

end PartFB

/-! ## Part FC. `entropy_to_marginals` (E1) -/

section PartFC

/-- (FC1) Exchangeability of the actual law: `(particleLaw δ σ f t).map (fun Z i => Z (π i)) = particleLaw δ σ f t` for every permutation `π`: `particleFlow` commutes with permutations (`particleFlow_facts`, item 7), `productLaw f 0 N` is permutation invariant (`CoulombCutoff.pi_map_perm`), and `Measure.map_map`.  [~30 lines] -/
theorem particleLaw_exchangeable (δ σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (f : ℝ → Phase → ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (π : Equiv.Perm (Fin N)) :
    (particleLaw (N := N) δ σ f t).map (fun Z i => Z (π i)) = particleLaw (N := N) δ σ f t := by
  sorry

/-- (FC2) Probability measures: `IsProbabilityMeasure (particleLaw δ σ f t)` (`DensityVersion`, `particleLaw_density`) and `IsProbabilityMeasure (productLaw f t m)` for `t ∈ [0,T]` (`markLaw_facts`).  [~15 lines] -/
theorem laws_probability (δ σ T pad Cd cd : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (m : ℕ) :
    IsProbabilityMeasure (particleLaw (N := N) δ σ f t) ∧ IsProbabilityMeasure (productLaw f t m) := by
  sorry

/-- (FC3) Assembly of `entropy_to_marginals` (statement copied): finiteness of the full entropy from `entropy_likelihood_identity` (an `ofReal`); `n := N / m` (`n * m ≤ N` by `Nat.div_mul_le_self`) in
`CoulombCutoff.klDiv_marginal_mul_le` (exchangeable case, FC1, FC2; `marginal μ m hm = μ.map (fun Z i => Z (Fin.castLE hm i))` by definition, and `productLaw f t m = Measure.pi (fun _ => markLaw f t)`);
the marginal entropy is finite since `n ≥ 1` (`1 ≤ m ≤ N`); Pinsker (`Infra/Probability/Pinsker.lean`, `tvDist ≤ √(2 KL)`) gives `(tv/2)² ≤ KL/2 ≤ KL`.  `toReal` is safe because the marginal entropy is `< ⊤`.  [~70 lines] -/
theorem entropy_to_marginals_assembly {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, ∀ m : ℕ, ∀ hm₁ : 1 ≤ m, ∀ hm : m ≤ N,
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) < ⊤ ∧
      klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) < ⊤ ∧
      (ENNReal.ofReal ((N/m:ℕ):ℝ)) *
        klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) ≤
          klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) ∧
      (tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)/2)^2 ≤
        (klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)).toReal := by
  sorry

end PartFC

/-! ## Part FD. `repulsive_main_from_plan` (T2) -/

section PartFD

/-- (FD1) Expectation of the likelihood (`≤ C p`): with `likelihood_stop_removed` (`C₁, c₁, N₁`), the pointwise bound `|likelihood t Z| ≤ B N core⁻² T` (F4 item 4) on the bad set and `|L| ≤ C₁ p` off it:
`∫ L t ∂productLaw f 0 N ≤ C₁ p + B T N^{7/3} (C₁ e^{-c₁ p}) ≤ (C₁+1) p` for `N ≥ N₀` (`outer_exp_absorbs`: `N^{7/3} e^{-c p} ≤ 1`).  For `t ∈ [0,T]`: `|L t| ≤ C₁ p` off `likelihoodBad` needs `t ∈ Icc 0 T` only.  [~50 lines] -/
theorem expected_likelihood_bound (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N ≤ C*likelihoodScale δ N := by
  sorry

/-- (FD2) Small `N` (`1 ≤ N < N₀`): `∫ L t ≤ B N core⁻² T ≤ B T N₀^{7/3}` (F4 item 4, probability measure), so the constant can be enlarged (`C ≥ B T N₀^{7/3}` since `p ≥ 1` for `N ≥ 1`: `1 ≤ N^{1/6-δ/8}`), and also `C e^{-c p} ≥ 1` for `p ≤ N₀` by taking `C ≥ e^{c N₀}`.  [~30 lines] -/
theorem small_N_constants (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N₀ : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → N < N₀ → 1 ≤ C*Real.exp (-c*likelihoodScale δ N) ∧
      ((N₀:ℝ)^3 ≤ C*(N:ℝ)^(1/6-δ/8:ℝ)) := by
  sorry

/-- (FD3) Arithmetic of the marginal bound: if `KL_N ≤ C p`, `n := N/m` (natural division), `1 ≤ m ≤ N`, `n * KL_m ≤ KL_N` then `KL_m ≤ 2 C m p/N` and `(tv/2)² ≤ KL_m` gives `tv/2 ≤ √(2C) √(m p/N)`; uses `(N:ℝ)/(2 m) ≤ (N/m:ℕ)` for `m ≤ N`.  [~40 lines, real arithmetic] -/
theorem marginal_arith (C p N m KLm KLN tv : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p) (hm : 1 ≤ m) (hmN : m ≤ N) (n : ℕ)
    (hn : (N:ℝ)/(2*m) ≤ n) (hKL : KLN ≤ C*p) (hmul : (n:ℝ)*KLm ≤ KLN) (hK0 : 0 ≤ KLm) (htv : (tv/2)^2 ≤ KLm) (htv0 : 0 ≤ tv) :
    tv/2 ≤ Real.sqrt (2*C)*Real.sqrt (m*p/N) := by
  sorry

/-- (FD4) Exponent arithmetic: `C p / N = C N^{-5/6-δ/8}` (`p = N^{1/6-δ/8}`, `rpow_sub`, `N ≥ 1`), giving the entropy-per-particle bound as an `ENNReal` inequality `klDiv/ofReal N ≤ ofReal (C N^{-5/6-δ/8})` from `klDiv = ofReal x`, `x ≤ C p`.  [~30 lines] -/
theorem kl_per_particle_arith (δ C x : ℝ) (N : ℕ) (hN : 1 ≤ N) (hC : 0 ≤ C) (hx : x ≤ C*likelihoodScale δ N) :
    ENNReal.ofReal x/ENNReal.ofReal (N:ℝ) ≤ ENNReal.ofReal (C*(N:ℝ)^(-5/6-δ/8:ℝ)) := by
  sorry

/-- (FD5) Assembly of `repulsive_main_from_plan` (statement copied): `DensityVersion` for all `N ≥ 1` is `particleLaw_density` (F3, proved); item 2 from `likelihood_stop_removed` for `N ≥ N₀` and `small_N_constants` below `N₀` (probability `≤ 1 ≤ C e^{-c p}`);
item 3 from `entropy_likelihood_identity`, `expected_likelihood_bound` (`N ≥ N₀`), `kl_per_particle_arith`, small `N` by FD2; item 4 from `entropy_to_marginals`, item 3 and `marginal_arith` (`toReal` of a finite entropy; `tvDist … / 2`).
The final `C` is the maximum of the constants of the four items (`c` from `likelihood_stop_removed`), chosen before `f` and `N`.  [~100 lines] -/
theorem repulsive_main_from_plan_assembly (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  sorry

end PartFD

/-! ## Part FE. The headline theorems of `Setting/Law.lean` -/

section PartFE

/-- (FE1) `repulsive_main_extended` is `repulsive_main_from_plan` with the same statement: after the move of `Setting/Law.lean` downstream of `Final/Main.lean`, `exact repulsive_main_from_plan δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc`.  [~5 lines] -/
theorem repulsive_main_extended_from_plan (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact repulsive_main_from_plan δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc

/-- (FE2) `repulsive_main` (σ ≤ δ/1000) follows from the extended version: `δ > 0` gives `δ/1000 < δ/2`, so `σ < δ/2`.  [~8 lines] -/
theorem repulsive_main_from_extended (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ ≤ δ/1000)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact repulsive_main_from_plan δ σ T pad Cdata cdata hδ hδ' hσ (by linarith) hT hpad hC hc

/-- (FE3) `linear_core_residence` (elementary, ~30 lines): `ε := 1/(2 cosh(√2 T))`, `x t = ε cosh(√2 t)`, `v t = ε √2 sinh(√2 t)`; `x'' = 2x`, `x 0 = ε > 0`, `v 0 = 0`, `0 < x t ≤ x T = 1/2 < 1` on `[0,T]` (`cosh` monotone on `[0,∞)`; Mathlib `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh`). -/
theorem linear_core_residence_proof (T : ℝ) (hT : 0 ≤ T) :
    ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1 := by
  sorry

/-- (FE4) The example datum is a short datum of Part A: `exampleDensity` is `C^∞`, positive, a probability density (normalisation `∫ exampleShape` is a finite positive constant: `exp(-√(1+|z|²)) ≤ e^{-|z|/…}` integrable), exponential velocity moment for `c = 1/2`,
`‖∇ log f‖ = |z|/√(1+|z|²) ≤ 1` and `‖∇² log f‖ ≤ 3`: `IsShortDatum (1/2) M 3 exampleDensity` for some `M`.  [~100 lines] -/
theorem example_isShortDatum : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1/2) M 3 exampleDensity := by
  sorry

/-- (FE5) A global classical solution with this datum exists (Part A, proved: `CoulombCutoff.exists_vpSolution_of_isShortDatum` with `ω = 1`, i.e. the repulsive sign of `E f t = selfField 1 f t`).  This lemma is the wrapper (~10 lines). -/
theorem example_solution_exists : ∃ f : ℝ → Phase → ℝ, CoulombCutoff.IsClassicalVPSolution 1 f ∧ f 0 = exampleDensity := by
  sorry

/-- (FE6) REGULARITY OF THE EXAMPLE [R, the only large item of Setting/Law, 600-800 lines; split FE6a-d]: the classical solution `f` of FE5 satisfies `RepulsiveData T pad C c f` on a short padded window `(-pad, T+pad)` (take `pad = T = 1/10`, smaller if needed):
(FE6a) bounded field: `‖E f t‖ ≤ C` for `|t| ≤ 1` (`ρ_t ∈ L¹ ∩ L^∞`, uniformly: `ρ_t(x) ≤ ∫ f_t dv` via the flow), hence tails: `|z| ≤ C'(|φ_{t}(z)| + 1)` for `|t| ≤ 1`;
(FE6b) bounds of the derivatives of orders 1-4 of the flow `φ_t` and its inverse by the variational equations, for `|t| ≤ 1`, which needs `E ∈ C^{3}` with bounded derivatives, i.e. `ρ_t ∈ C^{2,α}` bounded (`kernelConv_C2_holder` of Part A); bootstrap on a short interval (contraction in `C([−τ,τ]; C^{3,α})`) or the a priori estimate from the Picard iterates of `IsLEClass`;
(FE6c) `f_t = f_0 ∘ φ_{-t}` is `C^4` with exponential decay of the derivatives of orders ≤ 3 (FE6a, FE6b and the decay of the derivatives of `exampleDensity`), positive, a probability density, with `∫ f_t = 1` (`vp_mass_eq_one`);
(FE6d) `score f t = -∇_v log f_t` has derivatives of orders ≤ 3 bounded (chain rule from `log f_0` = `-√(1+|z|²) - log Z`, whose derivatives are bounded of all orders, composed with `φ_{-t}`), and the sum with `E` is `≤ C`.
Statement: -/
theorem example_data_class {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f) (h0 : f 0 = exampleDensity) :
    ∃ T pad C c : ℝ, RepulsiveData T pad C c f := by
  sorry

/-- (FE7) Non-stationarity: if `f t = f 0` for all `t ∈ (0,T]` then the equation at `t = 0` forces `v · (x + E_0(x)) = 0`... in the sign convention of `E f t = selfField 1 f t` (repulsive), `∂_t f(0,z) = -(v·∇_x f_0 + E_0·∇_v f_0) = (f_0/s)(v·x + E_0(x)·v)` with `s = √(1+|z|²)`; vanishing for all `v` gives `E_0(x) = -x`, unbounded, contradicting the bound of FE6a for `E_0`.  Hence `∃ t ∈ (0,T], ∃ z, f t z ≠ f 0 z` by the right derivative.  [~60 lines] -/
theorem example_nonstationary {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) (h0 : f 0 = exampleDensity) :
    ∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z := by
  sorry

/-- (FE8) Assembly of `repulsive_example` (statement copied): FE5, FE6, FE7. -/
theorem repulsive_example_assembly :
    ∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z) := by
  sorry

end PartFE

end RepulsiveChaos.FinalProofs
