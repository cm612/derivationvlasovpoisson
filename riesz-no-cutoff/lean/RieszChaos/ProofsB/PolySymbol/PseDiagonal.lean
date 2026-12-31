module

public import RieszChaos.ProofsB.Cut.SymbolDiagonal
public import RieszChaos.ProofsB.PolySymbol.PseTailPair

public import RieszChaos.ProofsB.PolySymbol.PseFullTail

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

theorem pse_joint_precision (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ) :
    ∀ᶠ N in atTop, ∃ R, cut_symbol_precision D.T (D.F N) a χ m N R ∧
      ∀ t ∈ profileTimeInterval D.T,
        let L := pse_full_error (N := N) (D.F N) a χ R t
        Integrable L (productLaw (D.F N) t N) ∧
        configL1Norm (D.F N) t L ≤ (N:ℝ)^(-(m:ℝ)) := by
  let e := 1/((m:ℝ)+1)/2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨τ,hτ,C,hC,H⟩ := mthree_truncated_symbol_power_jets ha hχ m he
  obtain ⟨B,hB,HB⟩ := pse_symbol_tail_pair D hmix ha hχ hτ ((m:ℝ)+1)
  obtain ⟨G,hG,HG⟩ := pse_full_tail D hmix ha hχ hτ ((m:ℝ)+1)
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop G),
    eventually_ge_atTop (1:ℕ)] with N h1 h2 h3 hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := one_pos.trans_le hn
  refine ⟨(N:ℝ)^τ,⟨Real.one_le_rpow hn hτ.le,?_,?_⟩,?_⟩
  · intro t hs z j hj
    refine (H N hN t hs z j hj).trans ((mul_le_mul_of_nonneg_right
      (show C ≤ (N:ℝ)^e from h1) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hn0,show e+e = 1/((m:ℝ)+1) by unfold e; ring]
  · intro t hs hprob q hq r b L
    obtain ⟨hi,hj⟩ := HB N hN t hs q hq
    refine ⟨hi,hj.trans ((mul_le_mul_of_nonneg_right
      (show B ≤ (N:ℝ) from h2) (by positivity)).trans_eq ?_)⟩
    rw [show -((m:ℝ)+1) = -(m:ℝ) + (-1) by ring,Real.rpow_add hn0,Real.rpow_neg_one]
    field_simp

  · intro t hs L
    obtain ⟨hi,hj⟩ := HG N hN t hs
    refine ⟨hi,hj.trans ((mul_le_mul_of_nonneg_right
      (show G ≤ (N:ℝ) from h3) (by positivity)).trans_eq ?_)⟩
    rw [show -((m:ℝ)+1) = -(m:ℝ) + (-1) by ring,Real.rpow_add hn0,Real.rpow_neg_one]
    field_simp

theorem pse_symbol_precision_eventually (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ) :
    ∀ᶠ N in atTop, ∃ R, cut_symbol_precision D.T (D.F N) a χ m N R := by
  filter_upwards [pse_joint_precision D hmix ha hχ m] with N h
  obtain ⟨R,hR,_⟩ := h
  exact ⟨R,hR⟩

#print axioms pse_joint_precision
#print axioms pse_symbol_precision_eventually

end RieszChaos.ProofsB
