module

public import VPFPChaos.Tracking.H3P1Projection

/-!
# P1 bridge from the ENNReal Hölder estimate to the repaired projection predicate

The weighted Hölder proof is an `ℝ≥0∞` statement.  To identify its right-hand
moment with `trkH3_Y` (defined by a real Bochner integral) we use the
integrability of the weighted `Y` integrand; then the repaired projection
predicate follows with constant `C` whenever `1 ≤ C`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- **P1 repaired H3 projection** under integrability of the weighted `Y` integrand. -/
theorem trkH3_p1_projection_repaired_of_integrable
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (_hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s C : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hC : 1 ≤ C)
    (hΦmeas : Measurable (Function.uncurry Φ))
    (hInt : Integrable (fun w : Fin (k + j) → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) volume) :
    trkH3_p1_projectionRepaired φ m N b M0 T E k _hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
  intro hΦnn
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hEN := trkH3_p1_projection_ennreal_bound (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (n := n) (k := k) _hk (q := q) (α := α)
    (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z)
    (lam := lam) (t := t) (s := s) (j := j) hkj hφ hN hq4 hlam ht hs hj hΦnn hΦmeas
  let f : (Fin (k + j) → Phase) → ℝ := fun w =>
    (Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
      trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
      trkH3_Wcal m q (k + j) w
  have hInt' : Integrable f volume := by simpa [f] using hInt
  have hnn : ∀ w, 0 ≤ f w := by
    intro w
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (Real.exp_pos _).le
        (trkH3_p1_hdens_nonneg φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w)) q)
      (trkH3_p1_Wcal_nonneg m q (k + j) w)
  have hI_nn : 0 ≤ ∫ w, f w := integral_nonneg hnn
  have hof : ENNReal.ofReal (∫ w, f w) =
      ∫⁻ w, ENNReal.ofReal (f w) ∂volume :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt' (Filter.Eventually.of_forall hnn)
  have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s := by
    unfold trkH3_Y
    exact Real.rpow_nonneg hI_nn _
  have hYeq : ENNReal.ofReal (trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s) =
      (∫⁻ w : Fin (k + j) → Phase, ENNReal.ofReal (f w) ∂volume) ^
        (1 / (q : ℝ) : ℝ) := by
    unfold trkH3_Y
    rw [← ENNReal.ofReal_rpow_of_nonneg hI_nn (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
    rw [hof]
  have hCnonneg : 0 ≤ C := le_trans (by norm_num) hC
  have hY_le : trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s ≤
      C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s := by
    calc trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s
        = 1 * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s :=
          (one_mul _).symm
      _ ≤ C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s :=
          mul_le_mul_of_nonneg_right hC hYnn
  have hR1 : ENNReal.ofReal (trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s) ≤
      ENNReal.ofReal (C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun fIn W Z lam t s) :=
    ENNReal.ofReal_le_ofReal hY_le
  refine hEN.trans ?_
  simp only [f] at hYeq
  rw [← hYeq]
  exact mul_le_mul_of_nonneg_right hR1 bot_le

/-- Special case `C = 1` of the repaired projection estimate. -/
theorem trkH3_p1_projection_repaired_one
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hΦmeas : Measurable (Function.uncurry Φ))
    (hInt : Integrable (fun w : Fin (k + j) → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) volume) :
    trkH3_p1_projectionRepaired φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s 1 j hkj Φ :=
  trkH3_p1_projection_repaired_of_integrable (C := 1) hk hkj hφ hN hq4 hlam ht hs hj
    (by norm_num) hΦmeas hInt

/-- Suggested literal repair with the measurability of `Φ` built into the
predicate's antecedent.  The current `trkH3_projection` has no measurability
hypothesis; without one the weighted Hölder step cannot be applied. -/
noncomputable def trkH3_p1_projectionRepairedMeas (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s C : ℝ)
    (j : ℕ) (hkj : k + j ≤ n)
    (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ) : Prop :=
  Measurable (Function.uncurry Φ) →
    trkH3_p1_projectionRepaired φ m N b M0 T E k _hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ

/-- The measurability-antecedent repaired projection, under integrability. -/
theorem trkH3_p1_projection_repairedMeas_of_integrable
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s C : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hC : 1 ≤ C)
    (hInt : Integrable (fun w : Fin (k + j) → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) volume) :
    trkH3_p1_projectionRepairedMeas φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
  intro hΦmeas
  exact trkH3_p1_projection_repaired_of_integrable hk hkj hφ hN hq4 hlam ht hs hj hC
    hΦmeas hInt

/-- Variant of the repaired projection bridge using finiteness of the ENNReal
moment instead of an explicit `Integrable` hypothesis. -/
theorem trkH3_p1_projection_repaired_of_lintegral_ne_top
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s C : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hC : 1 ≤ C)
    (hΦmeas : Measurable (Function.uncurry Φ))
    (hFin : (∫⁻ w : Fin (k + j) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) ∂volume) ≠ ⊤) :
    trkH3_p1_projectionRepaired φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
  let hd : (Fin (k + j) → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
  let f : (Fin (k + j) → Phase) → ℝ := fun w =>
    (Real.exp (lam s * trkH3_Hk φ N (k + j) w) * hd w) ^ q *
      trkH3_Wcal m q (k + j) w
  have hnn : ∀ w, 0 ≤ f w := by
    intro w
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (Real.exp_pos _).le
        (trkH3_p1_hdens_nonneg φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w)) q)
      (trkH3_p1_Wcal_nonneg m q (k + j) w)
  have hmeasHk : Measurable (trkH3_Hk φ N (k + j)) :=
    trkH3_p1_Hk_measurable hφ (by omega : 1 ≤ N) (k + j)
  have hmeasHd : Measurable hd :=
    trkH3_p1_hdens_measurable φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
  have hmeasf : AEMeasurable (fun w : Fin (k + j) → Phase => ENNReal.ofReal (f w)) volume := by
    have hexp : Measurable (fun w : Fin (k + j) → Phase =>
        Real.exp (lam s * trkH3_Hk φ N (k + j) w)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hmeasHk)
    have hW : Measurable (fun w : Fin (k + j) → Phase => trkH3_Wcal m q (k + j) w) :=
      (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q (k + j)).measurable
    exact (ENNReal.measurable_ofReal.comp
      (((hexp.mul hmeasHd).pow_const q).mul hW)).aemeasurable
  have hInt : Integrable f volume := by
    have hIntg := MeasureTheory.integrable_toReal_of_lintegral_ne_top hmeasf
      (by simpa [f, hd] using hFin)
    refine hIntg.congr (Filter.Eventually.of_forall fun w => ?_)
    exact (ENNReal.toReal_ofReal (hnn w))
  exact trkH3_p1_projection_repaired_of_integrable hk hkj hφ hN hq4 hlam ht hs hj hC
    hΦmeas (by simpa [f, hd] using hInt)


/-- **Actual repaired H3 projection predicate**, from integrability of the weighted
`Y` integrand.  This is the chief's P1 statement with the required measurability
premise; the remaining integrability input is explicit. -/
theorem trkH3_p1_projection_of_integrable
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (_hk : k ≤ n) {q : ℕ} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ}
    {t s C : ℝ} {j : ℕ} (hkj : k + j ≤ n)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N) (hq4 : 4 ≤ q)
    (hlam : trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t) (hj : j = 1 ∨ j = 2)
    (hC : 1 ≤ C)
    (hInt : Integrable (fun w : Fin (k + j) → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N (k + j) w) *
        trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + j) w) volume) :
    trkH3_projection φ m N b M0 T E k _hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
  intro hΦnn hΦmeas
  exact trkH3_p1_projection_repaired_of_integrable _hk hkj hφ hN hq4 hlam ht hs hj hC
    hΦmeas hInt hΦnn

end VPFPChaos.Tracking.H3
