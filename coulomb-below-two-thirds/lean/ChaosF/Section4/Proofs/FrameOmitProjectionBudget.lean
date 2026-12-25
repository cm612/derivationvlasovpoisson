module
public import ChaosF.Section4.Proofs.FrameOmitWeights

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory

/-- Integrating the velocities of a further omitted sublist uses the
weighted omission of the original contact list and the velocity cap
of its newly deleted labels. No velocity cap is assumed on the old
omitted labels. -/
theorem frame_omit_speed_integral {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N)
    (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0<I.h)
    (S₀ S : Finset (Fin N)) (δ Λ Λ' : ℝ) (m m' : ℕ)
    (hsub : S⊆S₀) (hContact : I.IsContactList E Z δ Λ m S₀)
    (hList : I.IsList Z Λ' m' S) :
    (∫ u in I.a..I.b,∑ i∈Sᶜ,‖(Z u i).2‖)≤I.h*(Λ+2*logScale N^2*Λ')*I.P := by
  let V := fun i : Fin N=>∫ u in I.a..I.b,‖(Z u i).2‖
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt
  have hvc (i : Fin N) : Continuous (fun u=>‖(Z u i).2‖) :=
    ((continuous_snd.comp ((continuous_apply i).comp hZc))).norm
  have hv (i : Fin N) : IntervalIntegrable (fun u=>‖(Z u i).2‖) volume I.a I.b :=
    (hvc i).intervalIntegrable _ _
  have hv₀ (i : Fin N) : 0≤V i := by unfold V; exact intervalIntegral.integral_nonneg ht.order (fun _ _=>norm_nonneg _)
  have he : Sᶜ=S₀ᶜ∪(S₀\S) := by
    ext i
    simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · intro hi
      by_cases h₀ : i∈S₀
      · exact Or.inr ⟨h₀,hi⟩
      · exact Or.inl h₀
    · exact fun h=>h.elim (fun h₀ hi=>h₀ (hsub hi)) And.right
  have hDis : Disjoint S₀ᶜ (S₀\S) :=
    Finset.disjoint_left.mpr fun i hi hj=>(Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp hj).1
  have hbase : ∑ i∈S₀ᶜ,V i≤I.h*Λ*I.P := by
    have h := (sum_le_sum (fun i (hi : i∈S₀ᶜ)=>show I.h⁻¹*V i≤1+‖(Z I.a i).2‖+‖(Z I.b i).2‖+I.h⁻¹*V i by linarith [norm_nonneg (Z I.a i).2,norm_nonneg (Z I.b i).2])).trans hContact.omitted
    rw [←mul_sum] at h
    have hm := mul_le_mul_of_nonneg_left h hh.le
    rw [←mul_assoc,mul_inv_cancel₀ hh.ne',one_mul] at hm
    exact hm.trans_eq (by ring)
  have hextra (i : Fin N) (hi : i∈S₀\S) : V i≤I.h*(2*logScale N^2) := by
    have hs := hContact.list.speed i (Finset.mem_sdiff.mp hi).1
    calc
      _ ≤ ∫ _ in I.a..I.b,2*logScale N^2 := intervalIntegral.integral_mono_on ht.order (hv i) intervalIntegrable_const hs
      _ ≤ _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; exact mul_le_mul_of_nonneg_right ht.length (by positivity)
  have hextraSum : ∑ i∈S₀\S,V i≤I.h*(2*logScale N^2)*Λ'*I.P := by
    calc
      _ ≤ ∑ _i∈S₀\S,I.h*(2*logScale N^2) := sum_le_sum hextra
      _ = ((S₀\S).card:ℝ)*(I.h*(2*logScale N^2)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hcard : ((S₀\S).card:ℝ)≤(Sᶜ.card:ℝ) := by
          exact_mod_cast card_le_card (show S₀\S⊆Sᶜ from fun i hi=>Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
        exact (mul_le_mul_of_nonneg_right (hcard.trans hList.missing) (by positivity)).trans_eq (by ring)
  rw [intervalIntegral.integral_finsetSum (fun i _=>hv i),he,sum_union hDis]
  exact (add_le_add hbase hextraSum).trans_eq (by ring)

/-- Projection row at a fixed time. All retained velocities have the
list speed cap. The velocities of the two omitted endpoints are
counted in the same omitted row, with qN=1. -/
theorem frame_omit_projection_row {N : ℕ} (hN : 2≤N) (X : Config N)
    (S : Finset (Fin N)) (V : ℝ) (hV : 0≤V)
    (hSpeed : ∀ i∈S,‖(X i).2‖≤V) :
    frameOmitProjRow X S≤(1+V)*(Sᶜ.card:ℝ)+2*∑ i∈Sᶜ,‖(X i).2‖ := by
  let D := Sᶜ
  let b := fun i : Fin N=>‖(X i).2‖
  let d := (D.card:ℝ)
  let B := ∑ i∈D,b i
  have hB : 0≤B := sum_nonneg fun i _=>norm_nonneg (X i).2
  have hd : 0≤d := by unfold d; positivity
  have hdN : d≤(N:ℝ) := by unfold d; exact_mod_cast (show D.card≤N from by simpa using (Finset.card_le_univ D))
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hqN : charge N*(N:ℝ)=1 := by unfold charge; field_simp
  have hsumS : ∑ i∈S,b i≤(N:ℝ)*V := by
    calc
      _ ≤ ∑ _i∈S,V := sum_le_sum hSpeed
      _ = (S.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card≤N from by simpa using Finset.card_le_univ S)) hV
  have hsum : ∑ i : Fin N,b i≤(N:ℝ)*V+B := by
    rw [←Finset.sum_add_sum_compl S]
    exact add_le_add hsumS le_rfl
  have hqd : charge N*d≤1 := (mul_le_mul_of_nonneg_left hdN hq).trans_eq hqN
  unfold frameOmitProjRow frameOmitProjW
  change ∑ i∈D,∑ j∈Finset.univ.erase i,charge N*(1+b i+b j)≤_
  calc
    _ ≤ ∑ i∈D,∑ j : Fin N,charge N*(1+b i+b j) := by
      exact sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _=>by unfold b; positivity)
    _ = charge N*((N:ℝ)*d+(N:ℝ)*B+d*∑ j : Fin N,b j) := by
      simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold d B
      ring
    _ ≤ charge N*((N:ℝ)*d+(N:ℝ)*B+d*((N:ℝ)*V+B)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hsum hd) _) hq
    _ = d+B+d*V+(charge N*d)*B := by
      calc
        _ = (charge N*(N:ℝ))*d+(charge N*(N:ℝ))*B+
            (charge N*(N:ℝ))*d*V+(charge N*d)*B := by ring
        _ = _ := by rw [hqN]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hqd hB
      change (1+V)*d+2*B ≥ _
      nlinarith only [h]

/-- Integrated projection row on a step. -/
theorem frame_omit_projection_integral {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env) (Z : ℝ→Config N)
    (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0<I.h)
    (S₀ S : Finset (Fin N)) (δ Λ Λ' : ℝ) (m m' : ℕ)
    (hsub : S⊆S₀) (hContact : I.IsContactList E Z δ Λ m S₀)
    (hList : I.IsList Z Λ' m' S) :
    (∫ u in I.a..I.b,frameOmitProjRow (Z u) S)≤
      I.h*(2*Λ+(1+6*logScale N^2)*Λ')*I.P := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt
  have hvc (i : Fin N) : Continuous (fun u=>‖(Z u i).2‖) :=
    (continuous_snd.comp ((continuous_apply i).comp hZc)).norm
  have hvel : IntervalIntegrable (fun u=>∑ i∈Sᶜ,‖(Z u i).2‖) volume I.a I.b :=
    (continuous_finsetSum _ fun i _=>hvc i).intervalIntegrable _ _
  have hrow : Continuous (fun u=>frameOmitProjRow (Z u) S) := by
    unfold frameOmitProjRow frameOmitProjW
    exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
      continuous_const.mul ((continuous_const.add (hvc i)).add (hvc j))
  have hvel' := frame_omit_speed_integral I E Z hZ ht hh S₀ S δ Λ Λ' m m' hsub hContact hList
  let d := (Sᶜ.card:ℝ)
  have hc : 0≤(1+2*logScale N^2)*d := by unfold d; positivity
  calc
    _ ≤ ∫ u in I.a..I.b,((1+2*logScale N^2)*d+2*∑ i∈Sᶜ,‖(Z u i).2‖) :=
      intervalIntegral.integral_mono_on ht.order (hrow.intervalIntegrable _ _)
        (intervalIntegrable_const.add (hvel.const_mul 2)) (fun u hu=>frame_omit_projection_row hN (Z u) S _ (by positivity) (fun i hi=>hList.speed i hi u hu))
    _ = (I.b-I.a)*((1+2*logScale N^2)*d)+2*(∫ u in I.a..I.b,∑ i∈Sᶜ,‖(Z u i).2‖) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hvel.const_mul 2),intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
    _ ≤ I.h*((1+2*logScale N^2)*(Λ'*I.P))+2*(I.h*(Λ+2*logScale N^2*Λ')*I.P) := by
      exact add_le_add ((mul_le_mul_of_nonneg_right ht.length hc).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hList.missing (by positivity)) hh.le))
        (mul_le_mul_of_nonneg_left hvel' (by norm_num))
    _ = _ := by ring

end ChaosF.Proofs
