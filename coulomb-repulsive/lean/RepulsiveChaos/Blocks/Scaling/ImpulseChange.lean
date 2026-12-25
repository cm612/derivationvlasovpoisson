module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Scaling.Force
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile

open MeasureTheory Set

/-- Oddness of the norm of `coreForce`. -/
lemma rs_coreForce_neg_norm (ε σ : ℝ) (x : Pos) : ‖coreForce ε σ (-x)‖ = ‖coreForce ε σ x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hn : ‖-x‖ = ‖x‖ := norm_neg x
  by_cases hle : ε ≤ ‖x‖
  · have hle' : ε ≤ ‖-x‖ := by rw [hn]; exact hle
    rw [coreForce, coreForce, ite_eq_right hnx, ite_eq_right hx, ite_eq_left hle', ite_eq_left hle]
    rw [rs_coulomb_norm (-x) hnx, rs_coulomb_norm x hx, hn]
  · have hle' : ¬ ε ≤ ‖-x‖ := by rw [hn]; exact hle
    rw [coreForce, coreForce, ite_eq_right hnx, ite_eq_right hx, ite_eq_right hle', ite_eq_right hle]
    simp only [norm_smul, hn]

/-- Half-sum over ordered pairs of a symmetric function. -/
lemma rs_half_sum {α : Type*} [LinearOrder α] (s : Finset α) (f : α → α → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    2 * ∑ a ∈ s, ∑ b ∈ s.filter (fun b => a < b), f a b
      = ∑ a ∈ s, ∑ b ∈ s.filter (fun b => b ≠ a), f a b := by
  simp only [Finset.sum_filter]
  have hS2 : ∑ a ∈ s, ∑ b ∈ s, (if b < a then f a b else 0)
      = ∑ a ∈ s, ∑ b ∈ s, (if a < b then f a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [hf y x]
  have hsplit : ∑ a ∈ s, ∑ b ∈ s, (if b ≠ a then f a b else 0)
      = ∑ a ∈ s, ∑ b ∈ s, (if a < b then f a b else 0)
        + ∑ a ∈ s, ∑ b ∈ s, (if b < a then f a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ne_of_gt h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, ne_of_lt h, not_lt.mpr h.le]
  rw [hsplit, hS2]
  ring

/-- Reindexing a symmetric pair sum along an injective map onto a finset. -/
lemma rs_reindex {n N : ℕ} (e : Fin n → Fin N) (he : Function.Injective e) (A : Finset (Fin N))
    (m : Finset (Fin n)) (hm : m.image e = A) (φ : Fin N → Fin N → ℝ) (hφ : ∀ a b, φ a b = φ b a) :
    ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), φ (e i) (e j)
      = ∑ a ∈ A, ∑ b ∈ A.filter (fun b => a < b), φ a b := by
  have h1 := rs_half_sum m (fun i j => φ (e i) (e j)) (fun i j => hφ _ _)
  have h2 := rs_half_sum A φ hφ
  have h3 : ∑ i ∈ m, ∑ j ∈ m.filter (fun j => j ≠ i), φ (e i) (e j)
      = ∑ a ∈ A, ∑ b ∈ A.filter (fun b => b ≠ a), φ a b := by
    rw [← hm]
    simp only [Finset.sum_filter, Finset.sum_image (fun x _ y _ h => he h)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp [he.eq_iff]
  linarith

/-- (RS8) Change of variables for the three integrals (`u = core s/W`, `ds = (W/core) du`; RS1 for the integrands; `∑` over the embedding is a bijection onto the final set):
(a) `W² growingImpulse = blockImpulse`; (b) `growingExterior ≤ (1/W) physicalExterior(blockActive)` (norm of the vector sum `≤` sum of norms), hence `≤ Cext k H/W` when `blockExterior ≤ Cext k H`;
(c) `ext_sum`: `∫ ∑_i ‖a.f‖ ≤ (1/W) physicalExterior(final set) ≤ B k` with `B := 1` once `Cext H/W ≤ 1`.  Stated for the impulse (a); (b), (c) are the same computation with `‖·‖`.
Correction (haikuC37): the hypothesis `hcov` (the embedding is onto the final set, as RS11 provides) was missing; without it the sum over `m` can omit labels of `blockActive` and (a) fails. -/
theorem impulse_change_of_variables {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (hN : 2 ≤ N) (p : StressParams) (hp : p.N = N)
    (hT : p.T = t*bumpW b.δ N/coreRadius b.δ N) (ht : 0 ≤ t) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (n : ℕ) (a : StressPaths n) (emb : Fin n ↪ Fin p.N)
    (hpath : ∀ u ∈ Icc 0 p.T, ∀ i, a.x u i = (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).1 ∧
        a.v u i = (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) (Fin.cast hp (emb i))).2)
    (hcov : ∀ ℓ : Fin N, ℓ ∈ blockActive b es t ↔ ∃ i : Fin n, Fin.cast hp (emb i) = ℓ) :
    (bumpW b.δ N)^2*growingImpulse p a (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) =
      blockImpulse b es t := by
  have hc : 0 < coreRadius b.δ N := rs_core_pos b.δ N hN
  have hW : 0 < bumpW b.δ N := rs_bump_pos b.δ N hN
  have hT0 : 0 ≤ p.T := by
    rw [hT]; exact div_nonneg (mul_nonneg ht hW.le) hc.le
  have hDS : ∀ X : Pos, dimForce p (‖X‖/coreRadius b.δ N)
      = (coreRadius b.δ N/(bumpW b.δ N)^2) * charge N * ‖coreForce (coreRadius b.δ N) b.σ X‖ := by
    intro X
    have h := dimForce_scaling b.δ b.σ p (by rw [hp]; exact hN) hsig hσ hσ' (by rw [hp]; exact hlam) X
    rw [hp] at h
    exact h
  have he : Function.Injective (fun i : Fin n => Fin.cast hp (emb i)) := by
    intro i j h
    apply emb.injective
    apply Fin.ext
    have := congrArg Fin.val h
    simpa using this
  -- the physical pair integrand at time u
  set K : ℝ → ℝ := fun u => ∑ ℓ ∈ blockActive b es u,
      ∑ ℓ' ∈ (blockActive b es u).filter (fun ℓ' => ℓ < ℓ'),
        (physicalPairForce b.δ b.σ (blockPath b u) ℓ ℓ' * pairSpeed (blockPath b u) ℓ ℓ') with hKdef
  have hsym : ∀ (u : ℝ) (ℓ ℓ' : Fin N), (physicalPairForce b.δ b.σ (blockPath b u) ℓ ℓ' * pairSpeed (blockPath b u) ℓ ℓ')
      = (physicalPairForce b.δ b.σ (blockPath b u) ℓ' ℓ * pairSpeed (blockPath b u) ℓ' ℓ) := by
    intro u ℓ ℓ'
    have h1 : ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u ℓ).1 - (blockPath b u ℓ').1)‖
        = ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u ℓ').1 - (blockPath b u ℓ).1)‖ := by
      rw [← neg_sub (blockPath b u ℓ).1 (blockPath b u ℓ').1, rs_coreForce_neg_norm]
    have h2 : ‖(blockPath b u ℓ).2 - (blockPath b u ℓ').2‖ = ‖(blockPath b u ℓ').2 - (blockPath b u ℓ).2‖ :=
      norm_sub_rev _ _
    unfold physicalPairForce pairSpeed
    rw [h1, h2]
  set m : ℝ → Finset (Fin n) := fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N)) with hmdef
  -- pointwise: the scaled pair sum equals (core/W³) times the physical integrand
  have hpair : ∀ s ∈ Icc 0 p.T, (∑ i ∈ m s, ∑ j ∈ (m s).filter (fun j => i < j), dimForce p (relR a s i j) * ‖relV a s i j‖)
      = (coreRadius b.δ N/(bumpW b.δ N)^3) * K (coreRadius b.δ N*s/bumpW b.δ N) := by
    intro s hs
    have hterm : ∀ i ∈ m s, ∀ j ∈ (m s).filter (fun j => i < j),
        dimForce p (relR a s i j) * ‖relV a s i j‖
          = (coreRadius b.δ N/(bumpW b.δ N)^3) * (physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (Fin.cast hp (emb i)) (Fin.cast hp (emb j))
              * pairSpeed (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) (Fin.cast hp (emb i)) (Fin.cast hp (emb j))) := by
      intro i _ j _
      have hR : relR a s i j = ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).1
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).1‖ / coreRadius b.δ N := by
        unfold relR relX
        rw [(hpath s hs i).1, (hpath s hs j).1, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        ring
      have hRV : ‖relV a s i j‖ = (bumpW b.δ N)⁻¹ * ‖(blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb i))).2
            - (blockPath b (coreRadius b.δ N*s/bumpW b.δ N) (Fin.cast hp (emb j))).2‖ := by
        unfold relV
        rw [(hpath s hs i).2, (hpath s hs j).2, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hW.le)]
      rw [hR, hRV, hDS]
      unfold physicalPairForce pairSpeed
      ring
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
    simp only [← Finset.mul_sum]
    congr 1
    -- reindex the label sums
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
      (fun ℓ ℓ' => physicalPairForce b.δ b.σ (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) ℓ ℓ'
        * pairSpeed (blockPath b (coreRadius b.δ N*s/bumpW b.δ N)) ℓ ℓ')
      (fun ℓ ℓ' => hsym (coreRadius b.δ N*s/bumpW b.δ N) ℓ ℓ')
  -- integrate
  have hint1 : growingImpulse p a m = ∫ s in Icc 0 p.T, (coreRadius b.δ N/(bumpW b.δ N)^3) * K (coreRadius b.δ N*s/bumpW b.δ N) := by
    unfold growingImpulse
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
  have hBI : blockImpulse b es t = ∫ u in Icc 0 t, K u := rfl
  rw [hint1, integral_const_mul, hsub, hBI]
  have hWne : bumpW b.δ N ≠ 0 := hW.ne'
  have hcne : coreRadius b.δ N ≠ 0 := hc.ne'
  field_simp

end RepulsiveChaos
