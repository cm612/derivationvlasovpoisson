module

public import RieszChaos.ProofsB.Cut.TrpSix
public import RieszChaos.ProofsB.Cut.SignTime
public import RieszChaos.ProofsB.S11Scale

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- The integrand in one summand of `cut_triple` before multiplication by the time weight. -/
noncomputable def cut_triple_piece (D : CutTrial) (n N : ℕ) (s : ℝ)
    (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) (a : CutTripleIndex N) (Z : Config N) :=
  ∫ t in (20 * signm D.row N)..signH D.row N, β t * cut_triple_value D n N s Θ a t Z

/-- Realise the restriction of the time weight to the triple's offset interval. -/
noncomputable def cut_triple_weight (r : ScalesRow) (N : ℕ) (β : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (20 * signm r N)).indicator β

/-- A single ordered pair of disjoint triple summands, conditional on the signed
rows and joint integrability on the configuration and time product. -/
theorem cut_triple_six_time_conditional (H : cut_signed_rows) (D : CutTrial) :
    cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2)
      fun n N s B =>
        ∀ a b : CutTripleIndex N, cut_triple_disjoint a b →
        ∀ β : ℝ → ℝ, (∀ t, |β t| ≤ 1) →
        ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
          (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
          let F : Fin 2 → ℝ → Config N → ℝ :=
            ![cut_triple_value D n N s Θ a, cut_triple_value D n N s Θ b]
          let w := cut_triple_weight D.row N β
          let μ := productLaw (D.F N) s N
          Integrable (fun q : Config N × (Fin 2 → ℝ) => ∏ e, w (q.2 e) * F e (q.2 e) q.1)
            (μ.prod (cut_timeLaw (signH D.row N) 2)) →
          let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
          Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤ B * signM D.row N ^ 2 := by
  filter_upwards [cut_triple_six_fixed_conditional H D] with n hn
  intro η hη
  obtain ⟨C, hC, hN⟩ := hn η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ), S11.eventually_forty_m_le_h D.row D.hrow]
    with N hN hN₁ hm
  intro s hs a b hab β hβ Θ hΘ hΘb
  dsimp only
  intro hi
  let F : Fin 2 → ℝ → Config N → ℝ :=
    ![cut_triple_value D n N s Θ a, cut_triple_value D n N s Θ b]
  let w := cut_triple_weight D.row N β
  let μ := productLaw (D.F N) s N
  let h := signH D.row N
  have hh : 0 < h := lengthScale_pos D.row.h hN₁
  have hm₀ : 0 ≤ signm D.row N := (lengthScale_pos D.row.m hN₁).le
  have hmh : 20 * signm D.row N ≤ h := by dsimp [h]; linarith
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  have hw (_ : Fin 2) (t : ℝ) (_ : t ∈ Icc 0 h) : |w t| ≤ 1 := by
    by_cases ht : t ∈ Ioi (20 * signm D.row N)
    · simpa [w, cut_triple_weight, indicator_of_mem ht] using hβ t
    · simp [w, cut_triple_weight, indicator_of_notMem ht]
  have hsign (u : Fin 2 → ℝ) (hu : ∀ e, u e ∈ Icc 0 h) :
      |∫ Z, ∏ e, F e (u e) Z ∂μ| ≤
      C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / h)^2 *
        signM D.row N ^ 2 := by
    simpa [F, Fin.prod_univ_two, μ, h] using
      (hN s hs a b hab Θ hΘ hΘb (u 0) (hu 0) (u 1) (hu 1)).2
  obtain ⟨hint, hb⟩ := cut_sign_time_conditional (μ := μ) hh.le F (fun _ => w) hw hi hsign
  have hpiece (c : CutTripleIndex N) (Z : Config N) :
      (∫ t in Ioc 0 h, w t * cut_triple_value D n N s Θ c t Z) =
      cut_triple_piece D n N s β Θ c Z := by
    unfold cut_triple_piece
    rw [intervalIntegral.integral_of_le hmh]
    have he' : (fun t => w t * cut_triple_value D n N s Θ c t Z) =
        (Ioi (20 * signm D.row N)).indicator
          (fun t => β t * cut_triple_value D n N s Θ c t Z) := by
      funext t
      by_cases ht : t ∈ Ioi (20 * signm D.row N) <;> simp [w, cut_triple_weight, ht]
    have hinterval : Ioc 0 h ∩ Ioi (20 * signm D.row N) =
        Ioc (20 * signm D.row N) h := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · exact fun ht => ⟨ht.2, ht.1.2⟩
      · exact fun ht => ⟨⟨lt_of_le_of_lt (mul_nonneg (by norm_num) hm₀) ht.1, ht.2⟩, ht.1⟩
    rw [he', setIntegral_indicator measurableSet_Ioi, hinterval]
  have hscale :
      (C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / h)^2 *
        signM D.row N ^ 2) * h^2 =
      C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2 * signM D.row N ^ 2 := by
    field_simp [hh.ne']
  exact ⟨by simpa [F, Fin.prod_univ_two, hpiece] using hint,
    by simpa [F, Fin.prod_univ_two, hpiece, hscale] using hb⟩

end RieszChaos.ProofsB
