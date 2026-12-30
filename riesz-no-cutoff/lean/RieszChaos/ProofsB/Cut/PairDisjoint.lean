module

public import RieszChaos.ProofsB.Cut.PairTime

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

theorem cut_pair_disjoint_time (H : cut_signed_rows) (H1 : cut_E1) (D : CutTrial) :
    cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2)
      fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
        ∀ i j k l : Fin N, i < j → k < l → cut_pair_disjoint (i,j) (k,l) →
        let p := cut_pair_term D n N s w
        |∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N| ≤ B := by
  filter_upwards [cut_pair_signed_fixed H D,H1 D] with n hn he
  intro η hη
  obtain ⟨C,hC,hN⟩ := hn η hη
  obtain ⟨_,_,hE⟩ := he η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hN,hE,eventually_ge_atTop (1:ℕ)] with N hN hE h1
  intro s hs w hw hw' i j k l hij hkl hd
  let μ := productLaw (D.F N) s N
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  let F : Fin 2 → ℝ → Config N → ℝ := ![cut_raw D n N s i j,cut_raw D n N s k l]
  have hh : 0 < signH D.row N := lengthScale_pos _ h1
  have hi := cut_pair_joint D n N s h1 hs w hw hw' i j k l hij hkl
    (fun a b hab => (hE s hs a b hab.ne).1)
  have hbound := cut_sign_time_conditional (μ := μ) hh.le F (fun _ => w) (fun _ t _ => hw' t)
    hi (C := C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N)^2)
    (fun u hu => by simpa [Fin.prod_univ_two,F,μ] using hN s hs i j k l hij hkl hd u hu)
  have heq :
      C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N)^2 *
        signH D.row N ^ 2 = C * (N : ℝ)^η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2 := by
    field_simp
  simpa [Fin.prod_univ_two,F,μ,cut_pair_term,heq] using hbound.2

end RieszChaos.ProofsB
