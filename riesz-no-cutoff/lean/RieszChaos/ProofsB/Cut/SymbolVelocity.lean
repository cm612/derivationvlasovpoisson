module

public import RieszChaos.ProofsB.Cut.SymbolSchwartz
public import RieszChaos.ProofsB.Cut.SymbolProjection
public import RieszChaos.ProofsB.M3.MarkVelocity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs Set Filter

theorem cut_symbol_decay_velocity {C b : ℝ} {x v : Pos} (hC : 0 ≤ C)
    (h : japaneseBracket (x,v)^8 * b ≤ C) :
    b ≤ C*(1+‖v‖^2)^(-(4:ℝ)) := by
  have hp := japaneseBracket_pos (x,v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_phaseNormSq_rpow_neg_le_velocity x v) hC)
  rw [← japaneseBracket_sq,Real.rpow_neg (by positivity),
    Real.rpow_natCast,← pow_mul,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans h)

theorem cut_symbol_velocity_meas {Q : Phase → Pos} {n : ℕ} (hQ : ContDiff ℝ n Q)
    (x : Pos) {k : ℕ} (hk : k ≤ n) :
    Continuous (fun v : Pos => iteratedFDeriv ℝ k (fun z => Q (z,v)) x) := by
  let L := ContinuousLinearMap.inl ℝ Pos Pos
  let M := ContinuousMultilinearMap.compContinuousLinearMapL (F := Pos) (fun _ : Fin k => L)
  have he (v : Pos) : iteratedFDeriv ℝ k (fun z => Q (z,v)) x =
      M (iteratedFDeriv ℝ k Q (x,v)) := by
    let G := fun y : Phase => Q (y + (0,v))
    have hG : ContDiff ℝ n G := hQ.comp (contDiff_id.add contDiff_const)
    have heq : (fun a => Q (a,v)) = G ∘ L := by funext a; simp [G,L]
    rw [heq,L.iteratedFDeriv_comp_right hG x (by exact_mod_cast hk)]
    have ht : iteratedFDeriv ℝ k G (L x) = iteratedFDeriv ℝ k Q (x,v) := by
      simpa [G,L] using iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Q) k (0,v) (L x)
    rw [ht]
    rfl
  simp_rw [he]
  exact M.continuous.comp ((hQ.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
    (continuous_const.prodMk continuous_id))

theorem cut_symbol_velocity_jets {Q : Phase → Pos} {n : ℕ} (hQ : ContDiff ℝ n Q)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, ∀ j ≤ n, japaneseBracket z ^ 8 * ‖iteratedFDeriv ℝ j Q z‖ ≤ C) :
    let F := fun x : Pos => ∫ v : Pos, Q (x,v)
    ContDiff ℝ n F ∧ ∀ j ≤ n, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j F x‖ ≤ C * ∫ v : Pos, (1+‖v‖^2)^(-(4:ℝ)) := by
  intro F
  let W := fun v : Pos => C * (1+‖v‖^2)^(-(4:ℝ))
  have hW : Integrable W := s2_integrable_vel_majorant.const_mul C
  have hb (x v : Pos) (m : ℕ) (hm : m ≤ n) :
      ‖iteratedFDeriv ℝ m (fun z => Q (z,v)) x‖ ≤ W v :=
    ((mthree_velocity_slice hQ v).2 m hm x).trans (cut_symbol_decay_velocity hC (h (x,v) m hm))
  have ht : HasFTaylorSeriesUpToOn n F
      (fun x m => ∫ v : Pos, iteratedFDeriv ℝ m (fun y => Q (y,v)) x) univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume) isOpen_univ
      (bound := fun _ => W) ?_ ?_ (fun _ _ => hW) ?_
    · intro x _ m hm
      exact (cut_symbol_velocity_meas hQ x (by exact_mod_cast hm)).aestronglyMeasurable
    · exact Eventually.of_forall fun v x _ m hm => hb x v m (by exact_mod_cast hm)
    · exact Eventually.of_forall fun v =>
        (mthree_velocity_slice hQ v).1.ftaylorSeries.hasFTaylorSeriesUpToOn univ
  refine ⟨contDiffOn_univ.mp ht.contDiffOn,?_⟩
  intro j hj x
  have he := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at he
  rw [← he,← integral_const_mul]
  exact norm_integral_le_of_norm_le hW (ae_of_all _ fun v => hb x v j hj)

end RieszChaos.ProofsB
