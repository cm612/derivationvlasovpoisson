module
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Restart.Shell.Taylor.LagSymm

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- Reference-list row bound towards the canonical set, with no condition
that the row centre itself belong to that set. This controls adding and
removing labels using the same row estimate. -/
theorem pairSum_list_delta {N : ℕ} (P : Phase→Phase→ℝ) (Z : Config N) (S A : Finset (Fin N))
    (hsym : ∀ z z',P z z'=P z' z) (R Crude m : ℝ) (hR : 0≤R) (hCrude : 0≤Crude)
    (hrow : ∀ i,(∑ j∈A.filter (fun j=>j≠i),|P (Z i) (Z j)|)≤R)
    (hcrude : ∀ z z',|P z z'|≤Crude)
    (hm : ((A\S).card:ℝ)+((S\A).card:ℝ)≤m) :
    |pairSum S P Z-pairSum A P Z|≤m*R+((S\A).card:ℝ)^2*Crude := by
  let W := (A\S)∪(S\A)
  let V := S\A
  let F := fun i j : Fin N => (if i∈S ∧ j∈S ∧ j≠i then P (Z i) (Z j) else 0)-
    (if i∈A ∧ j∈A ∧ j≠i then P (Z i) (Z j) else 0)
  let J := fun i j : Fin N => if i∈W ∧ j∈A ∧ j≠i then |P (Z i) (Z j)| else 0
  let E := fun i j : Fin N => if i∈V ∧ j∈V then Crude else 0
  have hW : (W.card:ℝ)≤m :=
    (show (W.card:ℝ)≤((A\S).card:ℝ)+((S\A).card:ℝ) by exact_mod_cast Finset.card_union_le (A\S) (S\A)).trans hm
  have hV : (V.card:ℝ)≤m :=
    (show (V.card:ℝ)≤(W.card:ℝ) by exact_mod_cast Finset.card_le_card (Finset.subset_union_right : V⊆W)).trans hW
  have hm0 : 0≤m := (by positivity : 0≤(W.card:ℝ)).trans hW
  have hpt (i j : Fin N) : |F i j|≤J i j+J j i+E i j := by
    have hSym : P (Z i) (Z j)=P (Z j) (Z i) := hsym _ _
    unfold F J E W V
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hai : i∈A <;> by_cases haj : j∈A <;>
      by_cases hij : j=i <;> simp only [Finset.mem_union,Finset.mem_sdiff,hi,hj,hai,haj,hij,not_true_eq_false,not_false_eq_true,
        true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,if_true,if_false,sub_self,sub_zero,zero_sub,abs_zero,abs_neg,
        add_zero,zero_add] <;> first | linarith [abs_nonneg (P (Z i) (Z j)),abs_nonneg (P (Z j) (Z i)),hcrude (Z i) (Z j),hSym] | simp_all [Ne.symm]
    all_goals rw [hSym]
  have hJ : (∑ i,∑ j,J i j)≤m*R := by
    have he (i : Fin N) : (∑ j,J i j)=if i∈W then ∑ j∈A.filter (fun j=>j≠i),|P (Z i) (Z j)| else 0 := by
      by_cases hi : i∈W
      · rw [if_pos hi,sum_finset_eq_indicator (A.filter (fun j=>j≠i))]
        apply Finset.sum_congr rfl
        intro j _
        simp [J,hi]
      · simp [J,hi]
    simp_rw [he]
    rw [← sum_finset_eq_indicator]
    refine (Finset.sum_le_sum fun i _=>hrow i).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hR
  have hE : (∑ i,∑ j,E i j)≤(V.card:ℝ)^2*Crude := by
    have he (i : Fin N) : (∑ j,E i j)=if i∈V then (V.card:ℝ)*Crude else 0 := by
      by_cases hi : i∈V
      · simp only [E,hi,true_and,if_true,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        congr 1;simp
      · simp [E,hi]
    simp_rw [he]
    rw [← sum_finset_eq_indicator,Finset.sum_const,nsmul_eq_mul]
    ring_nf; exact le_rfl
  have hF : (∑ i,∑ j,F i j)=2*(pairSum S P Z-pairSum A P Z) := by
    unfold F
    rw [← show offdiagSum S (fun i j=>P (Z i) (Z j))-offdiagSum A (fun i j=>P (Z i) (Z j))=
      (∑ i,∑ j,((if i∈S ∧ j∈S ∧ j≠i then P (Z i) (Z j) else 0)-
        (if i∈A ∧ j∈A ∧ j≠i then P (Z i) (Z j) else 0))) by rw [offdiagSum_indicator,offdiagSum_indicator];simp only [Finset.sum_sub_distrib]]
    rw [offdiagSum_twice_pairSum S P Z (fun i j=>hsym _ _),offdiagSum_twice_pairSum A P Z (fun i j=>hsym _ _)]
    ring
  have hAbs : |∑ i,∑ j,F i j|≤∑ i,∑ j,|F i j| := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _)
  have hsum : (∑ i : Fin N,∑ j : Fin N,|F i j|)≤∑ i : Fin N,∑ j : Fin N,(J i j+J j i+E i j) :=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpt i j))
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f:=fun i j=>J j i)] at hsum
  rw [hF,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hAbs
  change _≤m*R+(V.card:ℝ)^2*Crude
  nlinarith only [hAbs,hsum,hJ,hE,show 0≤(V.card:ℝ)^2*Crude by positivity]

/-- IP5 exactly, the canonical-list comparison. Symmetry holds without
regularity of the marks: the near kernel is odd by its radial definition. -/
theorem list_change_bound (δ σ : ℝ) (χ : ℝ → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (Z : Config N) (canon S₁ S₂ : Finset (Fin N)) (γ Cc Crude : ℝ) (m : ℝ)
    (hrows : CanonicalRows δ σ χ f φ t Z canon γ)
    (hcrude : ∀ z z', |primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'| ≤ Crude)
    (hm₁ : ((canon \ S₁).card:ℝ) + ((S₁ \ canon).card:ℝ) ≤ m) (hm₂ : ((canon \ S₂).card:ℝ) + ((S₂ \ canon).card:ℝ) ≤ m) :
    |pairSum S₁ (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z -
        pairSum S₂ (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
      2*m*(spacingD N*(N:ℝ)^(-γ))+2*m^2*Crude := by
  let P := primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t
  have hodd (x : Pos) : nearForce χ δ σ N (-x)=-nearForce χ δ σ N x := by
    unfold nearForce radialForce
    rw [norm_neg,coreForce_odd,smul_neg]
  have hsym (z z' : Phase) : P z z'=P z' z := by
    unfold P primitiveP
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun u _=>?_
    rw [centredScore_symm_any (T:=0) (pad:=0) (C:=0) (c:=0) hodd]
  have hrow (i : Fin N) : (∑ j∈canon.filter (fun j=>j≠i),|P (Z i) (Z j)|)≤spacingD N*(N:ℝ)^(-γ) := by
    refine (Finset.sum_le_sum fun j _=>le_add_of_nonneg_right (show 0≤avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)| by unfold avgTau;positivity)).trans
      (hrows.2 i)
  have hR : 0≤spacingD N*(N:ℝ)^(-γ) := by unfold spacingD;positivity
  have hCrude : 0≤Crude := (abs_nonneg _).trans (hcrude 0 0)
  have h1 := pairSum_list_delta P Z S₁ canon hsym _ Crude m hR hCrude hrow hcrude hm₁
  have h2 := pairSum_list_delta P Z S₂ canon hsym _ Crude m hR hCrude hrow hcrude hm₂
  change |pairSum S₁ P Z-pairSum S₂ P Z|≤_
  have he : pairSum S₁ P Z-pairSum S₂ P Z=(pairSum S₁ P Z-pairSum canon P Z)-(pairSum S₂ P Z-pairSum canon P Z) := by ring
  rw [he]
  have hS1 : ((S₁\canon).card:ℝ)≤m := by linarith [show 0≤((canon\S₁).card:ℝ) by positivity]
  have hS2 : ((S₂\canon).card:ℝ)≤m := by linarith [show 0≤((canon\S₂).card:ℝ) by positivity]
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤((S₁\canon).card:ℝ)) hS1 2) hCrude
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤((S₂\canon).card:ℝ)) hS2 2) hCrude
  have ht := abs_sub (pairSum S₁ P Z-pairSum canon P Z) (pairSum S₂ P Z-pairSum canon P Z)
  nlinarith only [ht,h1,h2,h3,h4]

end RepulsiveChaos.RestartRest
