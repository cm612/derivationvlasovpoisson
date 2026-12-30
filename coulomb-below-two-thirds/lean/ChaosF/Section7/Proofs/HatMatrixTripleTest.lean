module
public import ChaosF.Section7.Proofs.HatMatrixConfidence
public import ChaosF.Section7.Proofs.MatrixFractionalTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000 in
noncomputable def hatMatrixTripleActual {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (κ z B : ℝ) :=
  hatMatrixProbeTuple F L χ (κ*z) (fun a=>hatMatrixMask F L B (a 1) (a 0))
    (hatMatrixActualWeight N 1 (fun w=>charge N/z^2*matrixTripleAux F L false w))

set_option maxHeartbeats 800000 in
theorem hat_matrix_triple_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let U := hatMatrixTripleActual F L χ κ z ((250000/gz 2 N)*(Cc*logScale N^mc))
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧
        curJointLaw F N L.I.a Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤3*(2*Real.exp 1+6)*k ∧
          ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),U a Z≤
            (2*Real.exp 1+6)*(C*logScale N^3*(N*scTau N^3)) := by
  obtain ⟨Cp,Dh,hCp,hDh,N₀,hprobe⟩ := hat_matrix_confidence P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let K := 1+Cp*Dh * |A| * |B|
  have hK₀ : 0<K := by unfold K; positivity
  refine ⟨K,hK₀,N₀,?_⟩
  intro F N L hN hF hOut hpad z hz k hk U
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hlog : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hF.two)
  have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  have hB : 0≤B := by unfold B; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  let μ := curJointMarkLaw F N L.I.a
  obtain ⟨hμ,hμh,hμp,H⟩ := hprobe F N L hN hF hOut 1 z hz
  letI : IsProbabilityMeasure μ := hμ
  let Q := fun w : Fin 3→Phase=>charge N/z^2*matrixTripleAux F L false w
  let Q' := hatMatrixCoarseMajor N 1 (matrixCoarseWeight F N L.I.a Cf) Q
  obtain ⟨hQm,hQ₀,hQ'm,hQ'f⟩ := hat_matrix_triple_major_facts F L false P Bs T pad Cf cf hF hpad z
  have hcoef : 0≤charge N/z^2 := div_nonneg hq (sq_nonneg _)
  let m₀ := (charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)*(B*charge N*scTau N^2*logScale N)
  have hm₀ : 0≤m₀ := by unfold m₀; positivity
  have hmean : (∫⁻ w,Q' w ∂(Measure.pi fun _ : Fin 3=>μ))≤ENNReal.ofReal m₀ := by
    have T := hat_matrix_triple_mean F L false P Bs T pad Cf cf hF hpad μ (ENNReal.ofReal Dh) hμh hμp (charge N/z^2) hcoef
    refine T.trans_eq ?_
    unfold m₀
    simp only [ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)),
      ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh),ENNReal.ofReal_mul hcoef]
    unfold A B
    ac_rfl
  obtain ⟨G,hGm,hGp,hG⟩ := H (hatMatrixActualWeight N 1 Q) hQm hQ₀ Q' hQ'm hQ'f
    (fun w _ hA=>hat_matrix_major_dom N 1 (matrixCoarseWeight F N L.I.a Cf) Q w (Or.inl hA)) m₀ hm₀ hmean k hk
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ
  let D := K*logScale N^3*(N*scTau N^3)
  have hD : 0<D := by unfold D; positivity [show 0<logScale N from zero_lt_one.trans_le (prc_logScale_ge_one hF.two)]
  have hscale : (N:ℝ)^3*(Cp*(z/scRf N)^2*m₀)≤D := by
    have he : (N:ℝ)^3*(Cp*(z/scRf N)^2*m₀)=Cp*Dh*A*B*logScale N^3*(N*scTau N^3) := by
      unfold m₀ charge
      field_simp [hn.ne',hz₀.ne',hR.ne']
    rw [he]
    have hK : Cp*Dh*A*B≤K := by unfold K; rw [abs_of_nonneg hA,abs_of_nonneg hB]; linarith
    unfold D
    gcongr
  let S := fun a : Fin 3→Fin N=>Finset.univ.image a
  have hcard (a : Fin 3→Fin N) : (S a).card≤3 := Finset.card_image_le.trans_eq (by simp)
  have hU (a : Fin 3→Fin N) : 0≤U a Z := by
    unfold U hatMatrixTripleActual hatMatrixProbeTuple
    split_ifs <;> first | exact hQ₀ _ | exact (show (0:ℝ)≤0 from le_rfl)
  obtain ⟨O,hO,hMass⟩ := matrix_fractional_confidence_trim S 3 hcard (fun a=>U a Z) hU D k hD
    (by exact_mod_cast (show 0<k by omega))
    (fun w hw J hJ hj=>by
      apply (hG Z hZ w hw J hJ hj).trans
      have H' := mul_le_mul_of_nonneg_left hscale (show 0≤2*Real.exp 1 by positivity)
      norm_num at H' ⊢
      linarith)
  refine ⟨O,by norm_num at hO ⊢; exact hO,?_⟩
  have he : (Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O))=Finset.univ.filter (fun a=>Disjoint O (S a)) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
      exact h r hi
    · intro h r hr
      exact Finset.disjoint_left.mp h hr (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rw [he]
  norm_num at hMass ⊢
  exact hMass

end ChaosF.Proofs
