module

public import ChaosF.Section9.Proofs.OmiRegularAbsorb
public import ChaosF.Section9.Proofs.OmiRegularBudget
public import ChaosF.Section9.Proofs.OmiRegularEstimate
public import ChaosF.Section9.Proofs.OmiFar
public import ChaosF.Section4.Proofs.RegularComponents
public import ChaosF.Section4.Proofs.TestedAnd

/-! # Regular omitted pairs with a test count independent of the list constants -/

@[expose] public section
namespace ChaosF.Proofs
open S9 Set MeasureTheory Classical

theorem omi_regular_uniform (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos) (m₁ : ℕ) :
    ∃ mt : ℕ,∀ (C' : ℝ) (m' : ℕ),∃ c : ℝ,0<c ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N ≥ N₀,2≤N→
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r→
        ∀ S : ℕ→Finset (Fin N),(∀ j<nSteps (innerLen T N) te,(R.inner E Z te j).IsList Z (C'*logScale N^m') m₁ (S j)) →
          ∑ j∈Finset.range (nSteps (innerLen T N) te),(let I := R.inner E Z te j
            ∫ u in I.a..I.b,∑ i∈(S j)ᶜ \ I.J,∑ i'∈((S j)ᶜ \ I.J).filter
              (fun i' =>i < i' ∧ ‖(Z u i).1-(Z u i').1‖<dm N), Fω E (Z u) i i')≤(N:ℝ)^(-c)*likelihoodScale N := by
  by_cases hT : 0 < T
  swap
  · refine ⟨0,fun _ _ => ⟨1,one_pos,0,?_⟩⟩
    intro E hE hET
    exact (hT (hET ▸ hE.data.T_pos)).elim
  obtain ⟨C,hC,m,mc,Nc,hcount⟩ := omi_regular_count_tested T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨V,hV,v,mv,Nv,hfar⟩ := omi_far_rows T pad Cf cf (a+1+1) (by linarith)
  obtain ⟨A,hA,u,b,ma,Na,hreg⟩ := regular_components_proof T pad Cf cf (a+1+1) (by linarith) r hr
  obtain ⟨K,hK,k,Nk,hest⟩ := omi_regular_estimate T pad Cf cf hT r hr b
  obtain ⟨d,hd,Nw,hw⟩ := omi_regular_work_budget T pad Cf cf hT r hr
  obtain ⟨Ng,hg⟩ := omi_regular_grid T hT
  refine ⟨max mc (max mv ma + 1) + 1, ?_⟩
  intro C' m'
  let D := K+|C'|+A*r.m₀+2*V
  let p := k+m'+u+v
  have hD : 0<D := by unfold D; positivity
  obtain ⟨c,hc,Nd,hpay⟩ := omi_regular_absorb D C T d hD hC hT hd m p
  refine ⟨c,hc,Nc+Nv+Na+Nk+Nw+Ng+Nd,?_⟩
  intro E hE hET N hn hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow h1 (by norm_num [eta])
  have h₁ := hcount E hE hET N (by omega) hN
  have h₂ := hfar E hE hET N (by omega) hN
  have h₃ := hreg E hE hET N (by omega) hN
  obtain ⟨𝒯,G,hcard,hgood,hpass⟩ := tested_and_proof hN le_rfl h₁
    (tested_and_proof hN le_rfl h₂ h₃ hp) hp
  refine ⟨𝒯,G,hcard,hgood,?_⟩
  intro te hte Z hZ hz R hR S hS
  have ht : te ∈ Icc 0 T := by
    obtain ⟨l,rfl⟩ := hte
    rw [hET]
    exact ⟨by positivity,min_le_left _ _⟩
  obtain ⟨hP,hF,hEx⟩ := hpass te hte Z hZ hz
  let M := D * logScale N ^ p
  have hL := st_logScale_one hN
  have hL₀ := zero_le_one.trans hL
  have hA₀ : 0 ≤ A * r.m₀ := by positivity
  have hbound (Y : ℝ) (i : ℕ) (hy : Y ≤ D) (hi : i ≤ p) : Y * logScale N ^ i ≤ M :=
    omi_regular_log_le hL hD.le hy hi
  have hKM := hbound K k (by unfold D; linarith [abs_nonneg C']) (by unfold p; omega)
  have hΛ := hbound C' m' (by unfold D; linarith [le_abs_self C']) (by unfold p; omega)
  have hAM := hbound (A*r.m₀) u (by unfold D; linarith [abs_nonneg C']) (by unfold p; omega)
  have hVM := hbound (2*V) v (by unfold D; linarith [abs_nonneg C']) (by unfold p; omega)
  have hgoal := hpay N (by omega) hN E.β hE.beta _ _ (hP R hR)
    (hw E hE hET N (by omega) hN Z hZ te ht R hR)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum] at hgoal
  refine le_trans (Finset.sum_le_sum ?_) hgoal
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let I := R.inner E Z te j
  obtain ⟨X,hX,hcomp⟩ := (hEx R hR j hj').2
  refine hest E hE hET N (by omega) hN Z hZ te R hR j hj' M _ hKM hΛ m₁ _ X
    (hS j hj') (fun i hi hi' => (hcomp i hi hi').1) ?_ ?_
  · have hpos : 0 ≤ likelihoodScale N := zero_le_one.trans hp
    have hpi : likelihoodScale N ≤ I.P := le_add_of_nonneg_right (Nat.cast_nonneg _)
    calc
      _ ≤ A * logScale N ^ u * likelihoodScale N * r.m₀ :=
        mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg _)
      _ = A * r.m₀ * logScale N ^ u * likelihoodScale N := by ring
      _ ≤ M * I.P := mul_le_mul hAM hpi hpos (by unfold M; positivity)
  · intro i
    obtain ⟨_,_,_,hab,_,hl⟩ := hg N (by omega) hN E hET R Z te j hj'
    have ha₀ : 0 ≤ I.a := by
      change 0 ≤ (j:ℝ)*innerLen E.T N
      unfold innerLen outerLen blockLen scBigH powScale
      have := hE.data.T_pos
      positivity
    have hb : I.b ≤ te := min_le_right _ _
    have hrow := (hF i I.a ⟨ha₀,hab.trans hb⟩ I.b ⟨hab,hb⟩).2
    have hH : 0 ≤ scH N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have htiny : (N:ℝ)^(-10:ℝ) ≤ scH N :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [eta])
    refine hrow.trans ?_
    calc
      _ ≤ V * logScale N ^ v * (scH N + scH N) :=
        mul_le_mul_of_nonneg_left (add_le_add hl htiny) (by positivity)
      _ = 2*V * logScale N ^ v * scH N := by ring
      _ ≤ M * scH N := mul_le_mul_of_nonneg_right hVM hH

theorem omi_regular_pairs (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (C' : ℝ) (m' m₁ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S j)) →
          ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
            ∫ u in I.a..I.b, ∑ i ∈ (S j)ᶜ \ I.J, ∑ i' ∈ ((S j)ᶜ \ I.J).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), Fω E (Z u) i i') ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  obtain ⟨mt,hmt⟩ := omi_regular_uniform T pad Cf cf a ha r hr m₁
  obtain ⟨c,hc,N₀,h⟩ := hmt C' m'
  exact ⟨c,hc,mt,N₀,h⟩

end ChaosF.Proofs
