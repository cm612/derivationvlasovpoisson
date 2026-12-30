module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightFastMean
public import ChaosF.Section5.Proofs.LightFarSlowRows
public import ChaosF.Section5.Proofs.LightFarFastActual
public import ChaosF.Section5.Proofs.LightGridTransfer

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Restore the fast sources after testing the slow signed row.
The missing mean is a deterministic integral, not a second
probability estimate. -/
theorem light_restore_fast_row {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    {N : ℕ} (w : Fin N→Ω) (A : Ω→V) (hA : Integrable A μ)
    (Bs Bf Bm : ℝ)
    (hs : ‖∑ j : Fin N,(S.indicator A (w j)-∫ z,S.indicator A z ∂μ)‖≤Bs)
    (hf : ‖∑ j∈univ.filter (fun j=>w j∉S),A (w j)‖≤Bf)
    (hm : (N:ℝ)*‖∫ z,Sᶜ.indicator A z ∂μ‖≤Bm) :
    ‖∑ j : Fin N,(A (w j)-∫ z,A z ∂μ)‖≤Bs+Bf+Bm := by
  have hAs := hA.indicator hS
  have hAf := hA.indicator hS.compl
  have hsplit (z : Ω) : A z=S.indicator A z+Sᶜ.indicator A z := by
    by_cases hz : z∈S <;> simp [hz]
  have hmean : ∫ z,A z ∂μ=(∫ z,S.indicator A z ∂μ)+(∫ z,Sᶜ.indicator A z ∂μ) := by
    rw [←integral_add hAs hAf]
    apply integral_congr_ae
    exact ae_of_all _ hsplit
  have hfast : (∑ j : Fin N,Sᶜ.indicator A (w j))=∑ j∈univ.filter (fun j=>w j∉S),A (w j) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : w j∈S <;> simp [hj]
  have hsum : (∑ j : Fin N,(A (w j)-∫ z,A z ∂μ))=
      (∑ j : Fin N,(S.indicator A (w j)-∫ z,S.indicator A z ∂μ))+
      (∑ j∈univ.filter (fun j=>w j∉S),A (w j))-
      N • (∫ z,Sᶜ.indicator A z ∂μ) := by
    have hc : (∑ _j : Fin N,∫ z,Sᶜ.indicator A z ∂μ)=N • (∫ z,Sᶜ.indicator A z ∂μ) := by simp
    rw [←hfast,←hc,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [hsplit (w j),hmean]
    abel
  rw [hsum]
  have hn : ‖N • (∫ z,Sᶜ.indicator A z ∂μ)‖≤(N:ℝ)*‖∫ z,Sᶜ.indicator A z ∂μ‖ := norm_nsmul_le
  refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _ |>.trans (add_le_add hs hf)) (hn.trans hm))

/-- One actual compact shell: combine the slow signed stochastic
cover and the fast arclength cover into a single spatial grid set. -/
theorem light_far_combined_rows {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (k : ℕ) (hy : h≤lightFarRadius k) (hy1 : lightFarRadius k≤1)
    (D B : ℝ) (hD : 0<D) (hB : 0<B)
    (hLip : ∀ x x' : Pos,‖x-x'‖≤lightFarRadius k/4→
        ‖lightFarShell χ (E.K N) h k x-lightFarShell χ (E.K N) h k x'‖≤D*‖x-x'‖/(lightFarRadius k)^3)
    (hsmall : (1+logScale N^2+Cf)*lightMesh N≤lightFarRadius k/4)
    (herr : 2*D*(1+logScale N^2+Cf)*lightMesh N/(lightFarRadius k)^3≤B)
    (hmesh : lightMesh N≤h)
    (hbox : logScale N^2+2*(logScale N^2+Cf+4)≤(N:ℝ)^2)
    (w : Config N) (M : Finset (LightFarKey N)) :
    let y := lightFarRadius k
    let μ := RepulsiveChaos.markLaw E.f b
    let S := {z : Phase|‖z.2‖≤logScale N^2}
    let F := univ.filter (fun j=>logScale N^2<‖(w j).2‖)
    let A := fun γ : LightFarKey N=>lightFarSlow (N:=N) χ E h b k
      (lightTimeGrid b h (N^10) γ.2) γ.1.val
    (∀ γ,(∀ j∈M,3*(2+logScale N^2+Cf)*y<‖γ.1.val-j.1.val‖)→
      ‖∑ j : Fin N,(A γ (w j)-∫ z,A γ z ∂μ)‖≤B)→
    (N:ℝ)*μ.real Sᶜ*(4*charge N/y^2)≤B→
    ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
      (Cs.card:ℝ)≤(M.card:ℝ)+(Cf+3)*(∑ j∈F,(1+‖(w j).2‖))*(4*charge N/y^2)/B ∧
      ∀ i,‖(w i).1‖≤logScale N^2→‖(w i).2‖≤logScale N^2→
        ¬InBalls ((10+4*logScale N^2+4*Cf)*y) Cs (w i).1→
        ∀ u∈Icc (b-h) b,
          let U := fun z : Phase=>charge N • lightFarShell χ (E.K N) h k ((E.φ u b (w i)).1-(E.φ u b z).1)
          ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂μ)‖≤4*B := by
  intro y μ S F A hgrid hmean
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData b hb).1
  have hy0 : 0<y := hh.trans_le hy
  have hq : 0<charge N := by unfold charge; positivity
  have hCf := hE.data.C_pos
  have hS : MeasurableSet S := measurableSet_le continuous_snd.norm.measurable measurable_const
  have hbox' : logScale N^2+(logScale N^2+Cf)*h+3≤(N:ℝ)^2 := by
    nlinarith [mul_le_of_le_one_right (show 0≤logScale N^2+Cf by positivity) hh1]
  obtain ⟨Cs,hsgrid,hscard,hs⟩ := light_far_slow_rows hχ hE hN hε hh hh1 hb hc k hy D B hD hLip hsmall herr hmesh
    (by linarith) w M hgrid
  obtain ⟨Mf,hfc,hfslow,hf⟩ := light_far_fast_actual hχ hE hN hε hh hh1 hb hc hmesh hbox' k hy hy1 B hB w
  obtain ⟨Cfset,hfgrid,hfcard,hfcover⟩ := light_grid_transfer N hN w Mf (logScale N^2) (2*(logScale N^2+Cf+4)*y)
    (by nlinarith [mul_le_of_le_one_right (show 0≤2*(logScale N^2+Cf+4) by positivity) hy1])
  refine ⟨Cs∪Cfset,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hsgrid hx
    · exact hfgrid hx
  · have hcard : ((Cs∪Cfset).card:ℝ)≤(Cs.card:ℝ)+(Cfset.card:ℝ) := by exact_mod_cast card_union_le Cs Cfset
    exact hcard.trans (add_le_add (by exact_mod_cast hscard) ((by exact_mod_cast hfcard : (Cfset.card:ℝ)≤Mf.card).trans hfc))
  intro i hxi hvi hfar u hu U
  have hsfar : ¬InBalls ((7+4*logScale N^2+4*Cf)*y) Cs (w i).1 := by
    intro ⟨x,hx,hd⟩
    exact hfar ⟨x,mem_union_left _ hx,hd.trans (by gcongr; linarith)⟩
  have hffar (j : Fin N) (hj : j∈Mf) : 2*(logScale N^2+Cf+4)*y<‖(w i).1-(w j).1‖ := by
    by_contra! hd
    obtain ⟨x,hx,he⟩ := hfcover (w i).1 hxi ⟨j,hj,hd⟩
    refine hfar ⟨x,mem_union_right _ hx,he.trans ?_⟩
    have hemesh : lightMesh N≤y := hmesh.trans hy
    nlinarith only [hemesh,hy0.le,mul_nonneg (show 0≤logScale N^2+Cf by positivity) hy0.le]
  have hsr := hs i hxi hvi hsfar u hu
  have hfr := hf i hxi hvi hffar u hu
  have huW := (ordConnected_Ioo).out hc hb hu
  obtain ⟨hUm,hUcap,_,_⟩ := light_far_shell_moments hχ hE hε hh hb huW k hy (E.φ u b (w i)).1
  have hi : Integrable U μ := (integrable_const (4*charge N/y^2)).mono' hUm.aestronglyMeasurable (ae_of_all _ hUcap)
  have heq (z : Phase) : S.indicator U z=lightFarSlow (N:=N) χ E h b k u (E.φ u b (w i)).1 z := by
    by_cases hz : z∈S
    · simp [S,U,lightFarSlow,indicator_of_mem hz,show ‖z.2‖≤logScale N^2 from hz]
    · simp [S,U,lightFarSlow,indicator_of_notMem hz,show ¬‖z.2‖≤logScale N^2 from hz]
  have hfilt : (univ.filter (fun j : Fin N=>w j∉S))=F := by ext j; simp [S,F,not_le]
  have hmc := (light_fast_integral_cap μ Sᶜ hS.compl U (4*charge N/y^2) (by positivity) hUcap).2
  have hmb : (N:ℝ)*‖∫ z,Sᶜ.indicator U z ∂μ‖≤B :=
    (mul_le_mul_of_nonneg_left hmc (by positivity)).trans (by simpa [mul_assoc] using hmean)
  have hsr' : ‖∑ j : Fin N,(S.indicator U (w j)-∫ z,S.indicator U z ∂μ)‖≤2*B := by
    simp_rw [heq]
    exact hsr
  have hfr' : ‖∑ j∈univ.filter (fun j=>w j∉S),U (w j)‖≤B := by rw [hfilt]; exact hfr
  exact (light_restore_fast_row μ S hS w U hi (2*B) B B hsr' hfr' hmb).trans_eq (by ring)

end ChaosF.Proofs

