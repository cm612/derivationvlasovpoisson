module
public import ThermalChaos.Infra.Flow.Assembly

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set

theorem fe_pair_add {N : ℕ} (U : Fin N→ℝ) :
    (∑ i,∑ j∈Finset.Ioi i,(U i+U j))=((N:ℝ)-1)*(∑ i,U i) := by
  rw [←fc_ordered_pairs (fun i _=>U i)]
  have he (i : Fin N) : Finset.univ.filter (fun j : Fin N=>j≠i)=Finset.univ.erase i := by ext j;simp [ne_comm]
  simp_rw [he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  by_cases hN : N=0
  · subst N; simp
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN)]
    norm_num

theorem fe_pair_const (N : ℕ) (c : ℝ) :
    (∑ i : Fin N,∑ _j∈Finset.Ioi i,c)=((N:ℝ)*((N:ℝ)-1)/2)*c := by
  have h := fe_pair_add (fun _ : Fin N=>c/2)
  have h' : c/2+c/2=c := by ring
  simp_rw [h',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  calc
    _ = ((N:ℝ)-1)*((N:ℝ)*(c/2)) := by
      simpa using h
    _ = _ := by ring

theorem fe_B_identity (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 1 ≤ N) (X : Fin N → Position g) :
    B g ρ X = BG g ρ X - q N * (∑ i, potential g ρ (X i).val) + (1/2 : ℝ) * (∫ x, potential g ρ x.val ∂mu g ρ) := by
  let U := fun i : Fin N=>potential g ρ (X i).val
  let m := ∫ x,potential g ρ x.val ∂mu g ρ
  let P := ∑ i,∑ j∈Finset.Ioi i,green g ((X i).val-(X j).val)
  have he : BG g ρ X=q N*(P-((N:ℝ)-1)*(∑ i,U i)+((N:ℝ)*((N:ℝ)-1)/2)*m) := by
    unfold BG Bkernel centered rowMean
    change q N*(∑ i,∑ j∈Finset.Ioi i,(green g ((X i).val-(X j).val)-U i-U j+m))=_
    simp_rw [←sub_add_eq_sub_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [fe_pair_add,fe_pair_const]
  rw [he]
  change q N*P-(∑ i,U i)+(N:ℝ)/2*m=_
  unfold q
  have hne : (N:ℝ)≠0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  field_simp
  ring

end ThermalChaos.FlowProofs
