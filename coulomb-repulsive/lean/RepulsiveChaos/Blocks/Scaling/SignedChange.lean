module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Scaling.Force
public import RepulsiveChaos.Blocks.Scaling.Velocity
public import RepulsiveChaos.Blocks.Scaling.Gradient
public import RepulsiveChaos.Blocks.Scaling.ImpulseChange
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile

open MeasureTheory Set

/-- Oddness of `coreForce`. -/
lemma rs_coreForce_neg (ε σ : ℝ) (x : Pos) : coreForce ε σ (-x) = -coreForce ε σ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coreForce]
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hn : ‖-x‖ = ‖x‖ := norm_neg x
  by_cases hle : ε ≤ ‖x‖
  · have hle' : ε ≤ ‖-x‖ := by rw [hn]; exact hle
    rw [coreForce, coreForce, ite_eq_right hnx, ite_eq_right hx, ite_eq_left hle', ite_eq_left hle]
    unfold CoulombCutoff.coulombKernel
    simp only [hn, one_mul, smul_neg]
  · have hle' : ¬ ε ≤ ‖-x‖ := by rw [hn]; exact hle
    rw [coreForce, coreForce, ite_eq_right hnx, ite_eq_right hx, ite_eq_right hle', ite_eq_right hle]
    rw [hn, smul_neg]

/-- The velocity gradient of the rescaled score, at a scaled phase point. -/
lemma rs_velGrad_formula (f : ℝ → Phase → ℝ) (T' c W : ℝ) (hW : W ≠ 0) (g : ℝ × Phase → ℝ) (s : ℝ)
    (hgs : ∀ x w : Pos, g (s,(x,w)) = -((W^2)⁻¹) * Real.log (f T' (c • x, W • w))) (z : Phase) :
    velGrad g s z = W⁻¹ • score f T' (c • z.1, W • z.2) := by
  unfold velGrad
  have hfun : (fun v => g (s,(z.1,v)))
      = fun w => -((W^2)⁻¹) * Real.log (f T' (c • z.1, W • w)) := by
    funext w
    simp only [hgs]
  have h1 : gradient (fun w => -((W^2)⁻¹) * Real.log (f T' (c • z.1, W • w))) z.2
      = W • gradient (fun y : Pos => -((W^2)⁻¹) * Real.log (f T' (c • z.1, y))) (W • z.2) :=
    rs_grad_comp_smul (fun y : Pos => -((W^2)⁻¹) * Real.log (f T' (c • z.1, y))) W hW z.2
  have h2 : gradient (fun y : Pos => -((W^2)⁻¹) * Real.log (f T' (c • z.1, y))) (W • z.2)
      = -((W^2)⁻¹) • gradient (fun y : Pos => Real.log (f T' (c • z.1, y))) (W • z.2) :=
    rs_grad_const_mul _ _ _
  rw [hfun, h1, h2]
  unfold score
  have key : ∀ G : Pos, W • (-((W^2)⁻¹) • G) = W⁻¹ • -G := by
    intro G
    match_scalars
    field_simp
  rw [key]

/-- (RS10) Signed work change of variables: for `g` as in RS9 (`D_{v'} g = W⁻¹ score` by the chain rule: `gradient` of `v' ↦ -W^{-2} log f(…, W v')`),
`W² signedGrowingWork p a m g = blockSigned b es t (fun u => score b.f (b.t₀+u))` (RS1-RS2, `dimForce • relN`, `du = (W/core) ds`).
Correction (haikuC37): the hypothesis `hcov` (embedding onto the final set, as in RS8 and RS11) was missing. -/
theorem signed_change_of_variables {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (hN : 2 ≤ N) (p : StressParams) (hp : p.N = N)
    (hT : p.T = t*bumpW b.δ N/coreRadius b.δ N) (ht : 0 ≤ t) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (n : ℕ) (a : StressPaths n) (emb : Fin n ↪ Fin p.N) (g : ℝ × Phase → ℝ)
    (hpath : ∀ u ∈ Icc 0 p.T, ∀ i, a.x u i = (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).1 ∧
        a.v u i = (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).2)
    (hg : ∀ u ∈ Icc 0 p.T, ∀ z, g (u,z) = -((bumpW b.δ N)^2)⁻¹*Real.log (b.f (b.t₀+coreRadius b.δ N*u/bumpW b.δ N) (coreRadius b.δ N • z.1,bumpW b.δ N • z.2)))
    (hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es t ↔ ∃ i : Fin n, Fin.cast hp (emb i) = ℓ) :
    (bumpW b.δ N)^2*signedGrowingWork p a (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) g =
      blockSigned b es t (fun u => score b.f (b.t₀+u)) := by
  have hc : 0 < coreRadius b.δ N := rs_core_pos b.δ N hN
  have hW : 0 < bumpW b.δ N := rs_bump_pos b.δ N hN
  have hT0 : 0 ≤ p.T := by
    rw [hT]; exact div_nonneg (mul_nonneg ht hW.le) hc.le
  have hDS : ∀ X : Pos, X ≠ 0 → dimForce p (‖X‖/coreRadius b.δ N) • (‖X‖⁻¹ • X)
      = ((coreRadius b.δ N/(bumpW b.δ N)^2) * charge N) • coreForce (coreRadius b.δ N) b.σ X := by
    intro X hX
    have h := rs_term b.δ b.σ p (by rw [hp]; exact hN) hsig hσ hσ' (by rw [hp]; exact hlam) X hX
    rw [hp] at h
    exact h
  have he : Function.Injective (fun i : Fin n => Fin.cast hp (emb i)) := by
    intro i j h
    apply emb.injective
    apply Fin.ext
    have := congrArg Fin.val h
    simpa using this
  set K : ℝ → ℝ := fun u => ∑ ℓ ∈ blockActive b es u,
      ∑ ℓ' ∈ (blockActive b es u).filter (fun ℓ' => ℓ < ℓ'),
        inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u ℓ).1-(blockPath b u ℓ').1))
          ((fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ) - (fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ')) with hKdef
  have hsym : ∀ (u : ℝ) (ℓ ℓ' : Fin N),
      inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u ℓ).1-(blockPath b u ℓ').1))
          ((fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ) - (fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ'))
        = inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u ℓ').1-(blockPath b u ℓ).1))
          ((fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ') - (fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ)) := by
    intro u ℓ ℓ'
    rw [← neg_sub (blockPath b u ℓ).1 (blockPath b u ℓ').1, rs_coreForce_neg, smul_neg,
      ← neg_sub ((fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ)) ((fun u => score b.f (b.t₀+u)) u (blockPath b u ℓ')),
      inner_neg_neg]
  set m : ℝ → Finset (Fin n) := fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)) with hmdef
  have hpair : ∀ s ∈ Icc 0 p.T, (∑ i ∈ m s, ∑ j ∈ (m s).filter (fun j => i < j),
      dimForce p (relR a s i j) * inner ℝ (relN a s i j) (velGrad g s (a.x s i, a.v s i) - velGrad g s (a.x s j, a.v s j)))
      = (coreRadius b.δ N/(bumpW b.δ N)^3) * K (coreRadius b.δ N*s/bumpW b.δ N) := by
    intro s hs
    have hvg : ∀ k : Fin n, velGrad g s (a.x s k, a.v s k)
        = (bumpW b.δ N)⁻¹ • score b.f (b.t₀ + coreRadius b.δ N*s/bumpW b.δ N) (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb k))) := by
      intro k
      have hgs : ∀ x w : Pos, g (s,(x,w)) = -((bumpW b.δ N)^2)⁻¹ * Real.log (b.f (b.t₀ + coreRadius b.δ N*s/bumpW b.δ N) (coreRadius b.δ N • x, bumpW b.δ N • w)) :=
        fun x w => hg s hs (x,w)
      rw [rs_velGrad_formula b.f _ (coreRadius b.δ N) (bumpW b.δ N) hW.ne' g s hgs (a.x s k, a.v s k)]
      simp only
      rw [(hpath s hs k).1, (hpath s hs k).2, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, smul_smul,
        mul_inv_cancel₀ hW.ne', one_smul]
    have hterm : ∀ i ∈ m s, ∀ j ∈ (m s).filter (fun j => i < j),
        dimForce p (relR a s i j) * inner ℝ (relN a s i j) (velGrad g s (a.x s i, a.v s i) - velGrad g s (a.x s j, a.v s j))
          = (coreRadius b.δ N/(bumpW b.δ N)^3) * inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
              ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1-(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1))
              ((fun u => score b.f (b.t₀+u)) (coreRadius b.δ N*s/bumpW b.δ N) (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i)))
                - (fun u => score b.f (b.t₀+u)) (coreRadius b.δ N*s/bumpW b.δ N) (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j)))) := by
      intro i _ j _
      have hXsub : (a.x s i - a.x s j) = (coreRadius b.δ N)⁻¹ • ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1) := by
        rw [(hpath s hs i).1, (hpath s hs j).1, smul_sub]
      have hR : relR a s i j = ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1‖ / coreRadius b.δ N := by
        unfold relR relX
        rw [hXsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        ring
      rw [hvg i, hvg j, ← smul_sub]
      by_cases hX : (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1 = 0
      · have hrel0 : relN a s i j = 0 := by
          unfold relN relX
          rw [hXsub, hX, smul_zero, smul_zero]
        rw [hrel0, inner_zero_left, mul_zero, hX]
        simp [coreForce]
      · have hn : ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1‖ ≠ 0 :=
          norm_ne_zero_iff.mpr hX
        have hrelN : relN a s i j = ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1‖⁻¹ •
              ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
                - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1) := by
          unfold relN relX
          rw [hR, hXsub, smul_smul]
          congr 1
          field_simp
        have hR' : dimForce p (relR a s i j) • relN a s i j
            = ((coreRadius b.δ N/(bumpW b.δ N)^2) * charge N) • coreForce (coreRadius b.δ N) b.σ
              ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
                - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1) := by
          rw [hR, hrelN, hDS _ hX]
        rw [← real_inner_smul_left, hR']
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
    simp only [← Finset.mul_sum]
    congr 1
    have hut : coreRadius b.δ N*s/bumpW b.δ N ≤ t := by
      have hsT : s ≤ p.T := hs.2
      have e1 : coreRadius b.δ N * p.T = t * bumpW b.δ N := by
        rw [hT]; field_simp
      have h2 : coreRadius b.δ N * s ≤ t * bumpW b.δ N := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left hsT hc.le
      rw [div_le_iff₀ hW]; exact h2
    have hm' : (m s).image (fun i : Fin n => Fin.cast hp (emb i)) = blockActive b es (coreRadius b.δ N*s/bumpW b.δ N) := by
      ext ℓ
      simp only [hmdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hℓ
        have hℓt : ℓ ∈ blockActive b es t := blockActive_mono b es hut hℓ
        obtain ⟨i, hi⟩ := (hcov ℓ).1 hℓt
        exact ⟨i, by rw [hi]; exact hℓ, hi⟩
    rw [hKdef]
    exact rs_reindex (fun i : Fin n => Fin.cast hp (emb i)) he _ (m s) hm'
      (fun ℓ ℓ' => inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
          ((blockPath b (coreRadius b.δ N*s/bumpW b.δ N) ℓ).1-(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) ℓ').1))
        ((fun u => score b.f (b.t₀+u)) (coreRadius b.δ N*s/bumpW b.δ N) (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) ℓ)
          - (fun u => score b.f (b.t₀+u)) (coreRadius b.δ N*s/bumpW b.δ N) (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) ℓ')))
      (fun ℓ ℓ' => hsym (coreRadius b.δ N*s/bumpW b.δ N) ℓ ℓ')
  have hint1 : signedGrowingWork p a m g
      = ∫ s in Icc 0 p.T, (coreRadius b.δ N/(bumpW b.δ N)^3) * K (coreRadius b.δ N*s/bumpW b.δ N) := by
    unfold signedGrowingWork
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => hpair s hs)
  have hκ : coreRadius b.δ N / bumpW b.δ N ≠ 0 := (div_pos hc hW).ne'
  have hκT : coreRadius b.δ N / bumpW b.δ N * p.T = t := by
    rw [hT]; field_simp
  have hsub : ∫ s in Icc 0 p.T, K (coreRadius b.δ N*s/bumpW b.δ N)
      = (bumpW b.δ N / coreRadius b.δ N) * ∫ u in Icc 0 t, K u := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    simp_rw [show ∀ s : ℝ, coreRadius b.δ N*s/bumpW b.δ N = coreRadius b.δ N / bumpW b.δ N * s from
      fun s => by ring]
    rw [intervalIntegral.integral_comp_mul_left K hκ, mul_zero, hκT, smul_eq_mul, inv_div]
  have hBS : blockSigned b es t (fun u => score b.f (b.t₀+u)) = ∫ u in Icc 0 t, K u := rfl
  rw [hint1, integral_const_mul, hsub, hBS]
  have hWne : bumpW b.δ N ≠ 0 := hW.ne'
  have hcne : coreRadius b.δ N ≠ 0 := hc.ne'
  field_simp

end RepulsiveChaos
