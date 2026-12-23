module

public import VPFPChaos.Stops.FirstTerms
public import VPFPChaos.Stops.HierStopped
public import VPFPChaos.Stops.HitSign
public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.Angular
public import VPFPChaos.Setting.Oddness

/-! # Assembly of the first approach (`Stops/FirstApproach.lean`)

Section F of `scratch/audit/FirstApproachPlan.lean`. `first_approach_pair` is copied from the plan and depends on
the `FirstTerms` lemmas (`init_term`, `gen_term`) and on `flux_term` (`FirstFlux`). The union over pairs
(`exit_R_attractive`) is in `FirstUnion`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-! ## F. Assembly (file `Stops/FirstApproach.lean`): proved -/

/-- A pointwise upper bound of the integrand bounds the interval integral, also without integrability. -/
theorem integral_le_of_le {f : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (h : ∀ u ∈ Set.Icc 0 T, f u ≤ B) :
    ∫ u in (0 : ℝ)..T, f u ≤ T * B := by
  by_cases hf : IntervalIntegrable f volume 0 T
  · have := intervalIntegral.integral_mono_on hT hf intervalIntegrable_const h
    simpa using this
  · rw [intervalIntegral.integral_undef hf]; positivity

theorem first_approach_pair (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → ∀ ι : Fin 2 → Fin D.N, Function.Injective ι →
        D.exitMass (fun _ z => rd I.geom (z (ι 0)).1 (z (ι 1)).1 ≤ rStarE D.N I.ε) ≤
          ENNReal.ofReal (C * Real.exp (4 * M ^ 2) * dStar D.N ^ 2) := by
  by_cases hl : 0 < l0 ∧ 2 * I.c * l0 ≤ 1
  swap
  · exact ⟨0, fun M _ => ⟨0, fun D h _ _ _ _ _ => absurd ⟨h ▸ D.hl0, h ▸ D.h2c⟩ hl⟩⟩
  obtain ⟨C, hC, hA⟩ := hang (-1) (Or.inr rfl) I.c I.σ l0 (1 / 8) I.c_pos I.σ_pos hl.1 hl.2 (by norm_num) (by norm_num)
  obtain ⟨CK, hCK0, hCK⟩ := K_near_regular I
  obtain ⟨Cm, hCm, hm⟩ := pair_mu_bound (I := I) hε l0 C0 hl.1
  obtain ⟨Cf, hCf, hf⟩ := pair_flux_bound (I := I) hε l0 C0 CA hl.1
  obtain ⟨Nh, hh⟩ := hit_lower (I := I) hε
  set K1 : ℝ := Cm + 2 * CK * Cm + 2 * Cf with hK1
  have hK1p : 0 ≤ K1 := by positivity
  refine ⟨2 * ((Cm + T0 * K1) * C), fun M hM => ?_⟩
  obtain ⟨Na, hNa, hA'⟩ := hA M hM
  refine ⟨max Na Nh, fun D h1 h2C h3C h4 h5 hN ι hι => ?_⟩
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := hA' D.N ((le_max_left _ _).trans hN)
  have hang' : IsAngular I D.N D.M D.l0 C Φ := by rw [h1, h4]; exact ⟨a1, a2, a3, a4, a5⟩
  have h3 : 3 ≤ D.N := hNa.trans ((le_max_left _ _).trans hN)
  have h2 : 2 ≤ D.N := by omega
  obtain ⟨m1, m2, m3⟩ := isMaj_all h3 D.hM hang'
  rw [h1] at m1 m2 m3
  set B : ℝ := C * dStar D.N ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨K, hK⟩ := psiPair_C3b (I := I) h3 D.hM hang'
  have hS := hier_stopped_ineq D h2 h3 hK (psiPair_nonneg hang')
  -- the three terms
  have e1 : ∫ w, psiPair I D.N D.M Φ w ∂(D.mu h2 0) ≤ Cm * B := by
    have := (init_term D hε h2 h3 hang').trans (hm D h2 h1 h2C 0 zero_le B _ hB0 m1)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (D.T : ℝ), u.toNNReal ≤ D.T := fun u hu => by
    rw [← Real.toNNReal_coe (r := D.T)]; exact Real.toNNReal_le_toNNReal hu.2
  have e2 := integral_le_of_le (f := fun u : ℝ => ((∫ z, (genK I.σ (psiPair I D.N D.M Φ) z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * psiPair I D.N D.M Φ z)
            ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => psiPair I D.N D.M Φ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal))) (T := D.T) (B := K1 * B) D.T.coe_nonneg (by positivity) (fun u hu => by
    have ht := hle u hu
    have g1 := (gen_term D hε hCK hCK0 h2 h3 hang' ht).trans
      (add_le_add (hm D h2 h1 h2C _ ht B _ hB0 m2) (mul_le_mul_right (hm D h2 h1 h2C _ ht B _ hB0 m3) _))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at g1
    have g2 := (flux_term D hε h3 hang' ht).trans (Finset.sum_le_sum fun i _ => hf D h3 h1 h2C h3C _ ht B _ hB0 m3 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), nsmul_eq_mul] at g2
    have : K1 * B = (Cm * B + 2 * CK * (Cm * B)) + ((2 : ℕ) : ℝ) * (Cf * B) := by rw [hK1]; push_cast; ring
    rw [this]
    exact add_le_add g1 g2)
  have hT0 : (D.T : ℝ) ≤ T0 := NNReal.coe_le_coe.2 h5
  have hS' := hS.trans (add_le_add e1 e2)
  have hS2 : Cm * B + D.T * (K1 * B) ≤ (Cm + T0 * K1) * B := by
    have : (D.T : ℝ) * (K1 * B) ≤ T0 * (K1 * B) := mul_le_mul_of_nonneg_right hT0 (by positivity)
    nlinarith
  -- relabel and conclude
  have hr := exitMass_relabel D (k := 2) (by norm_num) h2 ι hι (F := fun w => rd I.geom (w 0).1 (w 1).1 ≤ rStarE D.N I.ε)
    (measurableSet_le (measurable_rd_coord I.geom 0 1) measurable_const) (fun a w => by simp only [translate, rd_add_common])
  rw [hr]
  have hlow := (hh D h2 ((le_max_right _ _).trans hN) C Φ hang').trans (ENNReal.ofReal_le_ofReal (hS'.trans hS2))
  set X := D.exitMass (fun _ z => rd I.geom (z (Fin.castLE h2 0)).1 (z (Fin.castLE h2 1)).1 ≤ rStarE D.N I.ε) with hX
  set e : ℝ := Real.exp (-4 * D.M ^ 2) / 2 with he
  have hep : 0 < e := by positivity
  calc X = ENNReal.ofReal e⁻¹ * (ENNReal.ofReal e * X) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hep.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal e⁻¹ * ENNReal.ofReal ((Cm + T0 * K1) * B) := mul_le_mul_right hlow _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : e⁻¹ = 2 * Real.exp (4 * M ^ 2) := by
          rw [he, h4, inv_div, show -4 * M ^ 2 = -(4 * M ^ 2) by ring, Real.exp_neg]; field_simp
        rw [this, hB]; ring

end VPFPChaos.Stops
