module

public import RieszChaos.ProofsB.PolySymbol.PsjTransfer
public import RieszChaos.ProofsB.PolySymbol.PsjFlat
public import RieszChaos.ProofsB.PolySymbol.PsjSmall
public import RieszChaos.ProofsB.PolySymbol.PseRadius
public import RieszChaos.ProofsB.Cut.MixTrial
public import RieszChaos.ProofsB.Cut.MixShiftAll
public import RieszChaos.ProofsB.Cut.CoulMixtureClosure
public import RieszChaos.ProofsB.Cut.DiscardMixtureClose
public import RieszChaos.ProofsB.ZeroSub.ZsbCut

/-! # The microscopic estimate for a polynomial symbol and a flat profile

The profile is replaced by its mixtures with a positive envelope, of weight `N⁻²`, and the symbol
by its truncations at a radius which grows slower than every power of `N`. The truncated symbols
have the bounds of the score of the mixture. The truncation and the mixture are then removed. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Remove the truncation of the symbol. -/
theorem psj_untruncate (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) {R : ℕ → ℝ}
    (hA : ∀ N, D.a N = mthree_truncated_symbol D.χ (R N) a)
    (htail : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      let L := pse_full_error (N := N) (D.F N) a D.χ (R N) t
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-(0:ℝ)))
    (h : cut_coulomb_symbol_family_at D) : pse_symbol_at D.T D.F a D.S := by
  obtain ⟨V,hVm,hVt,⟨B,hB,hVb⟩,hVi,hVe⟩ := h
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (htail.and (eventually_ge_atTop (1:ℕ)))
  let P : (N : ℕ) → ConfigObservable N := fun N => if N₁ ≤ N then V N else fun _ _ => 0
  have hin {N : ℕ} (hN : N₁ ≤ N) : P N = V N := ite_eq_left hN
  have hout {N : ℕ} (hN : ¬ N₁ ≤ N) : P N = fun _ _ => 0 := ite_eq_right hN
  have key (N : ℕ) (hN : N₁ ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) :=
    pse_restore D (hN₁ N hN).2 (P := V N) (hA N) (hVi N (hN₁ N hN).2 s hs)
      ((hN₁ N hN).1 s (profileTimeInterval_subset hs))
  refine ⟨P,?_,?_,⟨B,hB,?_⟩,?_,?_⟩
  · intro N
    by_cases hN : N₁ ≤ N
    · rw [hin hN]
      exact hVm N
    · rw [hout hN]
      exact measurable_const
  · intro N
    by_cases hN : N₁ ≤ N
    · rw [hin hN]
      exact hVt N
    · rw [hout hN]
      exact (zero_boundedTransportCorrection D.T (D.S N)).transport
  · intro N s hs Z
    by_cases hN : N₁ ≤ N
    · rw [hin hN]
      exact hVb N s hs Z
    · rw [hout hN]
      simpa using hB
  · intro N s hs
    by_cases hN : N₁ ≤ N
    · rw [hin hN]
      exact (key N hN s hs).1
    · rw [hout hN]
      refine ⟨integrable_zero _ _ _,?_⟩
      simpa [particleTransportDerivative,derivWithin_const] using
        pse_bare D hm ha N (profileTimeInterval_subset hs)
  · intro ε hε
    obtain ⟨C,hC,H⟩ := hVe ε hε
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [H,eventually_ge_atTop N₁] with N H hN s hs
    have hX := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast (hN₁ N hN).2) hε.le
    rw [hin hN]
    exact ((key N hN s hs).2.trans (add_le_add (H s hs) hX)).trans_eq (by ring)

/-- The estimate for a flat profile and a polynomial symbol, from the clipped estimate. -/
theorem psj_symbol_of_clipped (h8a : cut_E8a) {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f) {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {S : (N : ℕ) → ℝ → Config N → Config N} (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    pse_symbol_at T (fun _ => f) a S := by
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨g₀,hE⟩ := zsb_envelope hf
  obtain ⟨D₀,hDα,hDT,hDg,_,_,hDχ,hDr,hDS,hm,_⟩ :=
    cut_mix_trial hα hf.hT (zsb_cut_mixture hα hf hE) (zlgPhi_spec hα hf).2 hχ
      (row := scalesRowCoulomb) (Or.inr rfl) (by norm_num [scalesRowCoulomb]) hS
  have hT := hf.hT
  clear hE hf
  subst hDT hDg hDχ hDS
  obtain ⟨R,hR₁,hRj,_,hfull⟩ := pse_joint_radius D₀ hm ha hχ
  let b := fun N => mthree_truncated_symbol D₀.χ (R N) a
  have hb : CutSmallSymbol D₀.T b := psj_small hT ha hχ ⟨hR₁,hRj⟩
  let D : CutTrial :=
    { D₀ with
      a := b
      regime := Or.inr ⟨hm,Or.inr ⟨hDα,hb⟩⟩ }
  have hmD : CutMixture D.α D.T D.g D.flow.Φ D.F := hm
  have hsym : cut_mix_symbol D := Or.inr ⟨hDα,hb⟩
  have hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε := by
    intro ε hε
    obtain ⟨L,hL,H⟩ := hb.jets 0 hε
    refine ⟨L,hL,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN s hs z
    simpa only [norm_iteratedFDeriv_zero] using
      (H N hN s (profileTimeInterval_subset hs)).2 0 le_rfl z
  have h := cut_coul_family_of_midpoint_trial D hmD hsym hDα hDr hScore cut_mix_coul_middle
    h8a cut_E8b_proof
  exact psj_transfer D hmD ha (psj_untruncate D hmD ha (fun _ => rfl) (hfull 0) h)

end RieszChaos.ProofsB
