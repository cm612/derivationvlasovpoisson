module
public import RieszChaos.ProofsB.Cut.PathRepCap
public import RieszChaos.ProofsB.Cut.PathFixed

public import RieszChaos.ProofsB.Cut.TreeRepFixed
public import RieszChaos.ProofsB.Cut.TreeRepAttach
public import RieszChaos.ProofsB.Cut.TreeRepCap
public import RieszChaos.ProofsB.Cut.TreeRepTime

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The repeated prediction and all distinct attached visits are estimated
jointly on the marked law. -/
theorem cut_path_rep_good (D : CutTrial) (henv : cut_path_envelope_at D) (hloc : cut_path_local_at D)
    (hlip : cut_path_lip_at D) (κ : Type) [Fintype κ]
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, ∀ V : CutVisitLabels κ i j,
    (∫⁻ Z in cut_tri_good_marks D s N δ,
      ENNReal.ofReal ((∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2) *
      cut_tree_rep_switches D V Z ∂productLaw (D.F N) s N) ≤
      B * ENNReal.ofReal (((Finset.range (Nat.log 2 N+2)).card:ℝ)^2 *
        signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ))) *
      (ENNReal.ofReal ((N:ℝ)^η))^(Fintype.card κ+2) *
      (ENNReal.ofReal (signM D.row N))^Fintype.card κ := by
  have hf := cut_path_trial D
  obtain ⟨δ₁,hδ₁,hδη,C,hC,Hrad⟩ := hloc hη
  obtain ⟨δ₂,hδ₂,A,hA,Hcap⟩ := cut_path_rep_cap D hlip hη
  obtain ⟨B,hB,Hfixed⟩ := cut_path_rep_fixed D henv κ hη
  let δ := min δ₁ δ₂
  refine ⟨δ,lt_min hδ₁ hδ₂,B * ENNReal.ofReal C * ENNReal.ofReal A,by finiteness,?_⟩
  filter_upwards [Hrad,Hcap,Hfixed,eventually_ge_atTop (1:ℕ)] with N Hrad Hcap Hfixed hN
  intro s hs n hn i j V
  let G := cut_tri_good_marks D s N δ
  let μ := (productLaw (D.F N) s N).restrict G
  let X := (N:ℝ)^η
  let W := cut_tree_rep_switches D V
  let h := signH D.row N
  let R := signRstar D.row N
  let d : ℝ := D.row.d
  let I := Finset.range (Nat.log 2 N+2)
  let K := B * ENNReal.ofReal (C*X) * (ENNReal.ofReal X * ENNReal.ofReal (signM D.row N))^Fintype.card κ
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hsub (t : ℝ) (ht : δ ≤ t) : G ⊆ cut_tri_good_marks D s N t :=
    fun Z hz => ⟨hz.1,fun k => (hz.2 k).trans_le (Real.rpow_le_rpow_of_exponent_le hn' ht)⟩
  have hg : MeasurableSet G := cut_path_marks_measurable D hf s hs N δ
  have hw : Measurable W := cut_tree_rep_switches_meas D hN V
  have hmass (r : ℝ) (hr : 0 < r) :
      (∫⁻ Z, ENNReal.ofReal (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j r u Z) *
        W Z ∂μ) ≤ ENNReal.ofReal (h*r^(1+d)) * K := by
    refine (cut_tree_rep_time D n N s hN hs i j V.seed μ W hw r
      (ENNReal.ofReal (r^(1+d))*K) ?_).trans_eq ?_
    · intro u hu
      exact Hfixed s hs n hn δ₁ hδη G
        (hsub δ₁ (min_le_left _ _)) hg i j V u hu r hr (ENNReal.ofReal (C*X))
        (fun Z hz => Hrad s hs n hn i j Z V.seed (hsub δ₁ (min_le_left _ _) hz) u hu)
    · rw [ENNReal.ofReal_mul (signH_pos D.row hN).le,mul_assoc]
  have hcap (Z : Config N) (hz : Z ∈ G) (k : ℕ) (_ : k ∈ I) :
      (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (R/(2:ℝ)^k) u Z) ≤
        (A*X) * (R/(2:ℝ)^k)^(-1+d) := by
    have hR : 0 < R := signRstar_pos D.row hN
    exact Hcap s hs n hn i j Z V.seed (hsub δ₂ (min_le_right _ _) hz) _
      (by positivity) (div_le_self hR.le (one_le_pow₀ (by norm_num)))
  have H := cut_tree_rep_attach D n N s hN hs i j V.seed μ W hw K (A*X) (by positivity)
    ((ae_restrict_mem hg).mono hcap) (fun k _ => hmass _ (by have := signRstar_pos D.row hN; dsimp [R]; positivity))
  refine H.trans_eq ?_
  have hx : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg N) _
  let S := (I.card:ℝ)^2*h*R^(2*d)
  have hS : 0 ≤ S := by have := signH_pos D.row hN; have := signRstar_pos D.row hN; dsimp [S,h,R]; positivity
  have heq : (I.card:ℝ)^2*(A*X)*h*R^(2*d) = A*X*S := by dsimp [S]; ring
  change ENNReal.ofReal ((I.card:ℝ)^2*(A*X)*h*R^(2*d))*K =
    (B * ENNReal.ofReal C * ENNReal.ofReal A) * ENNReal.ofReal S *
      (ENNReal.ofReal X)^(Fintype.card κ+2) * (ENNReal.ofReal (signM D.row N))^Fintype.card κ
  rw [heq,ENNReal.ofReal_mul (mul_nonneg hA hx),ENNReal.ofReal_mul hA]
  dsimp only [K]
  rw [ENNReal.ofReal_mul hC,mul_pow,pow_add,pow_two]
  ac_rfl

end RieszChaos.ProofsB
