module

public import RieszChaos.ProofsB.SoftReverse.RvsEndVal
public import RieszChaos.ProofsB.SoftReverse.RvsEndHyp
public import RieszChaos.ProofsB.SoftReverse.RvsEndIn
public import RieszChaos.ProofsB.SoftReverse.RvsEndC
public import RieszChaos.ProofsB.SoftReverse.RvsTraDist
public import RieszChaos.ProofsB.SoftReverse.RvsSoftSeq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- The sequence form of the total-variation statement along an all-`j` sequence `φ`
(`φ → ∞`, all bounds at every index). -/
theorem rvsEnd_allj {σ T c : ℝ} {β : ℝ → ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (hT1 : T ≤ 1) (hc : 0 < c)
    (hβc : ∀ t ∈ softTimeInterval T, c * t ≤ β t)
    {C : ℝ} {N₀ : ℕ}
    {K : (N : ℕ) → (t : ℝ) → Option (RvsRevKernel (vlasovMeasure (fd N) t)
      (softLogScale σ N) (C * (N : ℝ) ^ σ) C (C * t))}
    {ρ : (N : ℕ) → ℝ → Config N → ℝ}
    (hN : rvsEndIn σ β T fin fd S C N₀ K ρ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφ100 : ∀ j, 100 ≤ φ j)
    (hφN : ∀ j, N₀ ≤ φ j) (hφlog : ∀ j, 2 ≤ Real.log (φ j))
    (hσlog : ∀ j, 1 ≤ σ * Real.log (φ j))
    (t : ℕ → ℝ) (ht : ∀ j, t j ∈ softTimeInterval T)
    (k : ℕ → ℕ) (hk1 : ∀ j, 1 ≤ k j) (hkφ : ∀ j, k j ≤ φ j)
    (hkN : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (k j : ℝ))
    (hP : ∀ j, IsProbabilityMeasure (particleLaw (S (φ j)) fin (t j)))
    (hF : ∀ j, IsProbabilityMeasure (oneParticleMeasure (fd (φ j) (t j)))) :
    (∀ a : ℝ, 0 ≤ a →
      Tendsto (fun j => ((k j : ℝ) / (φ j : ℝ)) *
        Real.sqrt (softLogScale σ (φ j) * β (t j))) atTop (𝓝 a) →
      Tendsto (fun j => tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hkφ j))
        (productLaw (fd (φ j)) (t j) (k j))) atTop
        (𝓝 (2 * RieszChaos.Concentration.standardNormalCDF (a / Real.sqrt 2) - 1))) ∧
    (Tendsto (fun j => ((k j : ℝ) / (φ j : ℝ)) *
        Real.sqrt (softLogScale σ (φ j) * β (t j))) atTop atTop →
      Tendsto (fun j => tvDistPaper (marginalLaw (S (φ j)) fin (t j) (k j) (hkφ j))
        (productLaw (fd (φ j)) (t j) (k j))) atTop (𝓝 1)) := by
  have hN0 := hN
  obtain ⟨hC, hCT, hCTσ, hKex, hK2, hρ1, hρ2⟩ := hN0
  have hφR : Tendsto (fun j => (φ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hLpos : ∀ j, (1 : ℝ) ≤ φ j := fun j => by
    have := hφ100 j; exact_mod_cast (show 1 ≤ φ j by omega)
  have hLog0 : ∀ j, 0 ≤ Real.log (φ j) := fun j => by
    have := hφlog j; linarith
  -- one-index data from the kernels
  obtain ⟨r, hr, m, F, h, d, hw⟩ := rvsEnd_wir (β := β) (fin := fin) (S := S) (fd := fd)
    (σ := σ) (T := T) (C := C) hσ0.le hC hCT N₀ K hKex φ t hφ100 hφN ht
    (fun j => hF j)
  have hℓ : ∀ j, softLogScale σ (φ j) = σ * Real.log (φ j) :=
    fun j => rvsEnd_softLogScale σ (show 1 ≤ φ j by have := hφ100 j; omega)
  have hx0 : ∀ j, 0 ≤ hsNorm (r j).D (r j).hsD := fun j => by
    unfold hsNorm; exact Real.sqrt_nonneg _
  have hxsq : ∀ j, hsNorm (r j).D (r j).hsD ^ 2 ≤ (1 / 20000) * Real.log (φ j) := by
    intro j
    have h1 : hsNorm (r j).D (r j).hsD ^ 2 ≤ C * t j * softLogScale σ (φ j) :=
      (hK2 (φ j) (hφN j) (t j) (ht j) (r j) (hr j)).2.2
    have h1' : C * t j * softLogScale σ (φ j) = C * t j * (σ * Real.log (φ j)) := by
      rw [hℓ j]
    have hCσL : 0 ≤ C * (σ * Real.log (φ j)) :=
      mul_nonneg hC.le (mul_nonneg hσ0.le (hLog0 j))
    have h2 : C * t j * (σ * Real.log (φ j)) ≤ C * T * σ * Real.log (φ j) := by
      calc C * t j * (σ * Real.log (φ j)) = (C * (σ * Real.log (φ j))) * t j := by ring
        _ ≤ (C * (σ * Real.log (φ j))) * T :=
          mul_le_mul_of_nonneg_left (ht j).2 hCσL
        _ = C * T * σ * Real.log (φ j) := by ring
    have h3 : C * T * σ * Real.log (φ j) ≤ (1 / 20000) * Real.log (φ j) :=
      mul_le_mul_of_nonneg_right hCTσ (hLog0 j)
    linarith
  have hδ2 : ∀ j, (1 / (φ j : ℝ)) ^ 2 ≤ 1 / 10000 := fun j => by
    have h100 : (100 : ℝ) ≤ φ j := by exact_mod_cast hφ100 j
    have hpos : (0 : ℝ) < φ j := by linarith
    have hinv : 1 / (φ j : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h100
    have h0 : 0 ≤ 1 / (φ j : ℝ) := by positivity
    nlinarith
  -- the asm sequence
  have hHS : ∀ j, rvsHS (h j) ≤ (1 / 2000) * Real.log (φ j) := fun j =>
    rvsEnd_hs_bound (rvsHS (h j)) (hsNorm (r j).D (r j).hsD) (1 / (φ j : ℝ)) (Real.log (φ j))
      (rvsEnd_rvsHS_nonneg _) (hx0 j) (by have := hφ100 j; positivity)
      (hw j).2.2.2.2.2.2.2.2.2.2.2.1 (hxsq j) (hδ2 j) (hφlog j)
  have hsym : ∀ j, RvsSymm (h j) := fun j x y => ((hw j).1 x y).symm
  have hop : ∀ j (x : RvsV (m j)), ‖h j x‖ ≤ (1 / 8) * ‖x‖ := fun j x => (hw j).2.2.2.2.1 x
  have hR : ∀ j z, ‖h j ((F j).e z)‖ ≤ Real.sqrt (C * σ * Real.log (φ j)) := fun j z => by
    have := (hw j).2.2.2.2.2.2.1 z
    rw [hℓ j, show C * (σ * Real.log (φ j)) = C * σ * Real.log (φ j) by ring] at this
    exact this
  have hL : ∀ j z w, |inner ℝ ((F j).e z) (h j ((F j).e w))| ≤ C * (φ j : ℝ) ^ σ :=
    fun j z w => (hw j).2.2.2.2.2.2.2.1 z w
  have hkl : ∀ j, (k j : ℝ) + ((φ j - k j : ℕ) : ℝ) = (φ j : ℝ) :=
    fun j => rvsEnd_sum_cast (φ j) (k j) (hkφ j)
  let A : rvsAsmSeq := rvsEndSeq (C * σ) C σ (mul_nonneg hC.le hσ0.le) hC.le hσ0.le hσ
    φ k hφ hk1 hkφ hkN m (fun j => vlasovMeasure (fd (φ j)) (t j)) (fun j => hF j) F h hsym hop
    hR hL hHS
  have hwc1 : ∀ j, (h j).toLinearMap.IsSymmetric := fun j => (hw j).1
  have hc4 : ∀ j, (1 + d j) * (1 + h j) = 1 := fun j => (hw j).2.2.2.1
  have hc6 : ∀ j, ‖h j‖ ≤ max (C * t j) 0 + 1 / (φ j : ℝ) := fun j => (hw j).2.2.2.2.2.1
  have hc10 : ∀ j, |rvsM (h j) - RieszChaos.m (r j).𝒞| ≤ 1 / (φ j : ℝ) :=
    fun j => (hw j).2.2.2.2.2.2.2.2.2.1
  have hc11 : ∀ j, |Real.sqrt (rvsHS (d j)) - hsNorm (r j).D (r j).hsD| ≤ 1 / (φ j : ℝ) :=
    fun j => (hw j).2.2.2.2.2.2.2.2.2.2.1
  have hc13 : ∀ N : ℕ, 0 < N → ∀ j, ∫ Z : Config N,
      (pairKernelAverage (r j).H Z - rvsForm (h j) Finset.univ (fun i => (F j).e (Z i)))^2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure (fd (φ j)) (t j)) ≤ (1 / (φ j : ℝ)) ^ 2 :=
    fun N hN' j => (hw j).2.2.2.2.2.2.2.2.2.2.2.2 N hN'
  have hAl : ∀ j, A.l j = φ j - k j := fun j => rfl
  have hφ1 : ∀ j, 1 ≤ φ j := fun j => by have := hφ100 j; omega
  have hℓT : Tendsto (fun j => softLogScale σ (φ j)) atTop atTop := by
    have e : (fun j => softLogScale σ (φ j)) = fun j => σ * Real.log (φ j) := funext hℓ
    rw [e]
    exact Tendsto.const_mul_atTop hσ0 (Real.tendsto_log_atTop.comp hφR)
  have hℓ1' : ∀ j, 1 ≤ softLogScale σ (φ j) := fun j => by rw [hℓ j]; exact hσlog j
  have hcb : ∀ j, c * t j ≤ β (t j) := fun j => hβc (t j) (ht j)
  have hH2 : ∀ j, |hsNorm (r j).D (r j).hsD ^ 2 - 4 * softLogScale σ (φ j) * β (t j)|
      ≤ C * t j * (1 + |Real.log (t j)|) :=
    fun j => (hK2 (φ j) (hφN j) (t j) (ht j) (r j) (hr j)).2.1
  have hH1 : ∀ j, |hsNorm (r j).D (r j).hsD ^ 2 - 4 * softLogScale σ (φ j) * β (t j)| ≤ C :=
    fun j => (hK2 (φ j) (hφN j) (t j) (ht j) (r j) (hr j)).1
  have hnh : ∀ j, ‖h j‖ ≤ C * t j + 1 / (φ j : ℝ) := fun j =>
    (hc6 j).trans (le_of_eq (by rw [max_eq_left (mul_nonneg hC.le (ht j).1)]))
  have hCT' : ∀ j, C * t j ≤ 1 / 9 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (ht j).2 hC.le) hCT
  have hAkl : ∀ j, ((A.k j : ℕ) : ℝ) + ((A.l j : ℕ) : ℝ) = (φ j : ℝ) := fun j => hkl j
  have huA : Tendsto (fun j => ∫ x : Fin (k j + A.l j) → RvsV (m j),
      rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ)) (-rvsM (h j) - rvsForm (h j) Finset.univ x)
        ∂(Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e))
      atTop (𝓝 1) := by
    refine Tendsto.congr (fun j => ?_) (rvs_asm_mean A)
    simp only [rvsAsmA]
    rw [hAkl j]
    rfl
  have hwA : Tendsto (fun j => ∫ x : Fin (k j + A.l j) → RvsV (m j),
      (condExp (MeasurableSpace.comap
          (fun x : Fin (k j + A.l j) → RvsV (m j) => fun i : Fin (k j) => x (Fin.castAdd (A.l j) i))
          inferInstance)
        (Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e)
        (fun x => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (h j) - rvsForm (h j) Finset.univ x)) x
        - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (A.hp j) - rvsForm (A.hp j) Finset.univ
              (fun i : Fin (k j) => x (Fin.castAdd (A.l j) i))))
        ^ 2
      ∂(Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e))
      atTop (𝓝 0) := by
    refine Tendsto.congr (fun j => ?_) (rvs_asm_cond A)
    simp only [rvsAsmA]
    rw [hAkl j]
    rfl
  -- the Gaussian-free part: the total-variation distance minus the value integral tends to zero
  have hdist := rvs_tra_dist φ hφ hφ1 t k hk1 hkφ S fin fd
    (fun j => vlasovMeasure (fd (φ j)) (t j)) (fun j => rfl) (fun j => hF j) hP
    m F h A.hp (fun j => RieszChaos.m (r j).𝒞) (fun j => (r j).H) (fun j => (r j).meas)
    (fun j => ⟨C * (φ j : ℝ) ^ σ, fun z w => (r j).bdd z w⟩)
    (fun j => ρ (φ j) (t j)) (fun j => (hρ1 (φ j) (hφN j) (t j) (ht j)).1)
    (fun j => fun Z => (hρ1 (φ j) (hφN j) (t j) (ht j)).2.1 Z)
    (fun j => (hρ1 (φ j) (hφN j) (t j) (ht j)).2.2.1)
    (fun j => (hρ1 (φ j) (hφN j) (t j) (ht j)).2.2.2)
    (rvsEnd_rho_hyps hN φ hφ hφN t ht (fun j => r j) hr).1
    (rvsEnd_rho_hyps hN φ hφ hφN t ht (fun j => r j) hr).2
    (fun j => rvsEnd_happ_of (φ j) (by have := hφ1 j; omega) _ (hc13 (φ j) (by have := hφ1 j; omega) j))
    (rvsEnd_M_tendsto φ hφ (fun j => rvsM (h j)) (fun j => RieszChaos.m (r j).𝒞) hc10)
    (fun j => ∫ x : Fin (k j + A.l j) → RvsV (m j), rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
        (-rvsM (h j) - rvsForm (h j) Finset.univ x)
        ∂(Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e))
    (fun j => ∫ x : Fin (k j + A.l j) → RvsV (m j),
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k j + A.l j) → RvsV (m j) => fun i : Fin (k j) => x (Fin.castAdd (A.l j) i))
            inferInstance)
          (Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e)
          (fun x => rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
            (-rvsM (h j) - rvsForm (h j) Finset.univ x)) x
          - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
              (-rvsM (A.hp j) - rvsForm (A.hp j) Finset.univ
                (fun i : Fin (k j) => x (Fin.castAdd (A.l j) i))))
          ^ 2
        ∂(Measure.pi fun _ : Fin (k j + A.l j) => (vlasovMeasure (fd (φ j)) (t j)).map (F j).e))
    huA hwA (fun j l hl => by
        obtain rfl : l = A.l j := by have := hAl j; omega
        rfl)
    (fun j l hl => by
        obtain rfl : l = A.l j := by have := hAl j; omega
        rfl)
  haveI hFi : ∀ j, IsProbabilityMeasure (vlasovMeasure (fd (φ j)) (t j)) := fun j => hF j
  constructor
  · intro a ha hlim
    obtain ⟨hHSa, hopa⟩ := rvsEnd_fin_ops A φ hφ hφ100 hkl hkφ T C c a σ hC.le hc hT1
      t (fun j => softLogScale σ (φ j)) (fun j => β (t j))
      (fun j => hsNorm (r j).D (r j).hsD) (fun j => (ht j).1) (fun j => (ht j).2) hcb hℓ1'
      hℓT hH2 hlim hx0 hxsq d hc4 hc11 hnh
    have hv := rvsEnd_fin_val A φ hφ hφ1 hkl hkφ hkN a ha hHSa hopa
    have hs := hdist.add hv
    rw [zero_add] at hs
    exact Tendsto.congr (fun j => sub_add_cancel _ _) hs
  · intro hlim
    obtain ⟨hpb, hHSi⟩ := rvsEnd_inf_ops A φ hφ hφ100 hkl hkφ T C c σ hC.le hc
      t (fun j => softLogScale σ (φ j)) (fun j => β (t j))
      (fun j => hsNorm (r j).D (r j).hsD) (fun j => (ht j).1) hCT' hcb hℓ1' hH1 hlim hx0 hxsq
      d hc4 hc11 hnh
    have hmom : ∀ j, RvsMom ((vlasovMeasure (fd (φ j)) (t j)).map (F j).e) := by
      intro j
      obtain ⟨Cb, -, hCb⟩ := (F j).bdd
      exact rvsEnd_mom (F j) Cb hCb
    have hv := rvsEnd_inf_val A φ hφ hφ1 hkφ hmom
      (fun j x => (ContinuousLinearMap.le_opNorm (A.hp j) x).trans
        (mul_le_mul_of_nonneg_right (hpb j) (norm_nonneg x)))
      hHSi
    have hs := hdist.add hv
    rw [zero_add] at hs
    exact Tendsto.congr (fun j => sub_add_cancel _ _) hs

end RieszChaos.ProofsB
