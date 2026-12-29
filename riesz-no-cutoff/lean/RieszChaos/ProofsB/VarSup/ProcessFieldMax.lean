module

public import RieszChaos.ProofsB.VarSup.ProcessMaximal
public import RieszChaos.ProofsB.VarSup.ProcessCriteria

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal

private theorem varSup_field_max_adjoint_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedData α T f} {φ : ProcessTest f T} (ψ : AdjointRepresentative D φ)
    {n : ℕ} (z : Config n) :
    Continuous (varSupAdjointSample ψ z) := by
  unfold varSupAdjointSample
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have hmap (i : Fin n) : Continuous (fun t : processTimeInterval T => (t.1, z i)) :=
    continuous_subtypeVal.prodMk continuous_const
  exact ψ.continuousOn.comp_continuous (hmap i) (fun t => ⟨t.2, mem_univ _⟩)

/-- The sweep maximal estimate controls the field error on each stopped prefix
for any finite family of tests. -/
theorem varSup_field_max {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X)
    (ha : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ A : VarSupSweep T n,
      (∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
        A.F t t z - A.F t 0 z = (X n z t).1 i - varSupAdjointSample (ψ i) z t) ∧
      (∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config n → ℝ≥0∞,
        (∫⁻ y, e y ∂productLaw f s n) ≤ ENNReal.ofReal η ∧
        ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
          ENNReal.ofReal |A.G t s z| ≤ e (P.S n s z))) :
    VarSupStoppedField P ψ X := by
  classical
  intro M _ ε he δ hd
  let E (i : Fin m) (n : ℕ) : Set (Config n) :=
    {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧
      ε < |(X n z t).1 i - varSupAdjointSample (ψ i) z t|}
  have hsingle (i : Fin m) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∀ᶠ n in atTop, initialProductLaw (f 0) n (E i n) ≤ d := by
    by_cases htop : d = ⊤
    · exact Eventually.of_forall fun _ => htop.symm ▸ le_top
    let η := d.toReal * ε / (T * Real.exp M)
    have hη : 0 < η :=
      div_pos (mul_pos (ENNReal.toReal_pos hd'.ne' htop) he) (mul_pos hf.hT (Real.exp_pos M))
    filter_upwards [ha i η hη] with n hn
    obtain ⟨A, hAeq, hAb⟩ := hn
    have hcont (z : Config n) (hz : IsCollisionFree z) :
        Continuous (fun t : processTimeInterval T => A.F t t z - A.F t 0 z) := by
      rw [funext (hAeq z hz)]
      exact ((continuous_apply i).comp (continuous_fst.comp (X n z).continuous)).sub
        (varSup_field_max_adjoint_continuous (ψ i) z)
    have hfree : ∀ᵐ z ∂initialProductLaw (f 0) n, IsCollisionFree z := by
      have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
      have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      exact fun z hz => Classical.byContradiction fun h =>
        hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
    have hbound : ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * ENNReal.ofReal η) /
        ENNReal.ofReal ε = d := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg M), ← ENNReal.ofReal_mul hf.hT.le,
        ← ENNReal.ofReal_div_of_pos he]
      have hel : T * (Real.exp M * η) / ε = d.toReal := by
        dsimp [η]
        field_simp [hf.hT.ne']
      rw [hel, ENNReal.ofReal_toReal htop]
    rw [← hbound]
    refine (measure_mono_ae ?_).trans (varSup_process_maximal P hx A M he hcont hAb)
    filter_upwards [hfree] with z hz
    rintro ⟨t, hp, hlarge⟩
    exact ⟨t, hp, (hAeq z hz t).symm ▸ hlarge⟩
  have hfinite (F : Finset (Fin m)) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∀ᶠ n in atTop, initialProductLaw (f 0) n {z | ∃ i ∈ F, z ∈ E i n} ≤ d := by
    induction F using Finset.induction_on generalizing d with
    | empty =>
      exact Eventually.of_forall fun _ => by simp
    | insert i F hi ih =>
      have hhalf := ENNReal.half_pos hd'.ne'
      filter_upwards [hsingle i (d / 2) hhalf, ih (d / 2) hhalf] with n h1 h2
      have hsub : {z | ∃ j ∈ insert i F, z ∈ E j n} ⊆
          E i n ∪ {z | ∃ j ∈ F, z ∈ E j n} := by
        rintro z ⟨j, hj, hz⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Or.inl hz
        · exact Or.inr ⟨j, hj', hz⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (ENNReal.add_halves d)))
  filter_upwards [hfinite Finset.univ δ hd] with n hn
  refine (measure_mono ?_).trans hn
  rintro z ⟨t, ht, i, hi⟩
  exact ⟨i, Finset.mem_univ i, t, ht, hi⟩

end RieszChaos.ProofsB
