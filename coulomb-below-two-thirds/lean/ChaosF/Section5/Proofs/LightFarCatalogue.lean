module
public import ChaosF.Section5.Proofs.LightFarOneTest
public import ChaosF.Section5.Proofs.LightFarCatalogueRates
public import ChaosF.Section5.Proofs.LightFarLevels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

/-- Joint far-shell event for the complete dyadic radius and
threshold catalogue, with a top threshold whose cover is empty. -/
theorem light_far_catalogue (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (T pad Cf cf a : ℝ) (ha : 0<a) (hCf : 0<Cf) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→
      ∀ N≥N₀,2≤N→∀ b∈Icc 0 T,b-scH N∈paddedWindow E.T pad→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f b N) G ∧
        ∀ w∈G,∃ J m : ℕ,(J:ℝ)≤5*logScale N ∧ 1≤J ∧ lightFarRadius J<scH N ∧
          (m:ℝ)≤11*logScale N ∧ (∀ k : Fin J,lightFarRadius k.val∈Icc (scH N) 1) ∧
          (∀ j : Fin m,aTh N*2^j.val≤C*bStar' N) ∧
          ∃ Cs : Fin J→Fin m→Finset Pos,
            (∀ k j,(Cs k j : Set Pos)⊆posGrid N ∧
              ((Cs k j).card:ℝ)≤C*likelihoodScale N*(
                1/((N:ℝ)*lightFarRadius k.val*(aTh N*2^j.val)^2)+
                1/((N:ℝ)*(lightFarRadius k.val)^2*(aTh N*2^j.val)))) ∧
            ∀ i,‖(w i).1‖≤logScale N^2→‖(w i).2‖≤logScale N^2→
              ∀ u∈Icc (b-scH N) b,∀ k : Fin J,
                let y := lightFarRadius k.val
                let U := fun z : Phase=>charge N • lightFarShell χ (E.K N) (scH N) k.val
                  ((E.φ u b (w i)).1-(E.φ u b z).1)
                ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂(RepulsiveChaos.markLaw E.f b))‖≤
                  4*aTh N+8*(∑ j : Fin m,if InBalls ((10+4*logScale N^2+4*Cf)*y) (Cs k j) (w i).1
                    then aTh N*2^j.val else 0) := by
  obtain ⟨H,hH,Ns,hNs⟩ := speed_tail_proof T pad Cf cf (a+2) (by linarith)
  obtain ⟨C₀,hC₀,Nt,hNt⟩ := light_far_one_test χ hχ T pad Cf cf (a+3) H (by linarith) hH.le hCf hcf
  obtain ⟨Nr,hNr⟩ := light_far_catalogue_rates
  let C := 4*C₀+1
  have hC : 1≤C := by unfold C; linarith
  obtain ⟨Nd,hNd⟩ := exists_nat_ge (2*C)
  refine ⟨C,by linarith,max Nd (max Ns (max Nt Nr)),?_⟩
  intro E hE hET N hN h2 b hb hc
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hL := mid_logScale_one_le N h2
  have hCN : 2*C≤(N:ℝ) := hNd.trans (by exact_mod_cast (show Nd≤N by omega))
  obtain ⟨heps,hpoly,hpaid⟩ := hNr N (by omega) h2
  have hεh : E.ε N≤scH N/4 := heps E.β hE.beta
  obtain ⟨J,hJ,hJ1,hJend,hJy⟩ := light_far_shell_count N h2
  obtain ⟨m,hm,hmTop,hmLevels⟩ := light_far_threshold_count N h2 C hC hCN
  let Γ := Fin J × Fin (m+1)
  let B := fun j : Fin (m+1)=>aTh N*2^j.val
  have hA0 : 0<aTh N := (inv_pos.mpr hNR).trans_le (light_far_scale_floor N h2).2
  have hB (j : Fin (m+1)) : aTh N≤B j := by
    unfold B
    exact le_mul_of_one_le_right hA0.le (one_le_pow₀ (by norm_num))
  have htest (γ : Γ) := hNt E hE hET N (by omega) h2 b hb hc hεh γ.1.val (hJy _ γ.1.isLt) (B γ.2) (hB γ.2)
  choose G hG hG' using htest
  have hcard : (Fintype.card Γ:ℝ)≤(N:ℝ)^2 := by
    simp only [Γ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have he : (m:ℝ)+1≤12*logScale N := by linarith
    exact (mul_le_mul hJ he (by positivity) (by positivity)).trans
      (by nlinarith only [hpoly])
  have hJoint := future_bin_union (productLaw E.f b N) (a+2) 2 hcard hpaid G (by
    intro γ
    rw [show a+2+1=a+3 by ring]
    exact hG γ)
  obtain ⟨Gs,hGs,hGs'⟩ := hNs E.f (hET ▸ hE.data) N (by omega) h2 b hb
  have hgood := future_good_inter h2 hJoint hGs
  refine ⟨(⋂ γ,G γ)∩Gs,⟨hgood.1,hgood.2.trans ?_⟩,?_⟩
  · simp only [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [(future_step_scales N h2).2.2.2.2.1]))
  intro w hw
  have hwG (γ : Γ) : w∈G γ := mem_iInter.mp hw.1 γ
  have hwS := hGs' w hw.2
  have hCtest (γ : Γ) := hG' γ w (hwG γ) hwS
  choose CS hCSgrid hCScard hCSrow using hCtest
  let top : Fin (m+1) := ⟨m,by omega⟩
  have htop (k : Fin J) : CS (k,top)=∅ := by
    have he := light_far_top_count N h2 (lightFarRadius k.val) (B top) C (hJy _ k.isLt).1 hC hmTop
    have hcount := (hCScard (k,top)).trans (show C₀*likelihoodScale N*(
        1/((N:ℝ)*lightFarRadius k.val*(B top)^2)+1/((N:ℝ)*(lightFarRadius k.val)^2*(B top)))≤C₀*(2/C) by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he hC₀.le)
    have hlt : C₀*(2/C)<1 := by rw [←mul_div_assoc]; unfold C; apply (div_lt_one (by positivity)).2; linarith
    have hcard0 : (CS (k,top)).card<1 := by exact_mod_cast hcount.trans_lt hlt
    exact card_eq_zero.mp (by omega)
  let liftJ (j : Fin m) : Fin (m+1) := ⟨j.val,by omega⟩
  let Cs := fun k j=>CS (k,liftJ j)
  refine ⟨J,m,hJ,hJ1,hJend,hm,fun k=>hJy _ k.isLt,fun j=>hmLevels _ j.isLt,Cs,?_,?_⟩
  · intro k j
    refine ⟨hCSgrid (k,liftJ j),(hCScard (k,liftJ j)).trans ?_⟩
    have hp := (future_step_scales N h2).2.2.2.2.1
    have hy0 := light_far_radius_pos k.val
    have hj0 : 0<aTh N*2^j.val := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp.le) (by positivity)
  intro i hxi hvi u hu k y U
  let v := ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂(RepulsiveChaos.markLaw E.f b))‖
  have ht : v≤4*(aTh N*2^m) := hCSrow (k,top) i hxi hvi (by rw [htop]; simp [InBalls]) u hu
  let P (j : ℕ) : Prop := if hj : j<m then InBalls ((10+4*logScale N^2+4*Cf)*y) (Cs k ⟨j,hj⟩) (w i).1 else False
  have hcover (j : ℕ) (hj : j<m) (hbig : v/4>aTh N*2^j) : P j := by
    unfold P
    rw [dif_pos hj]
    by_contra hno
    have he := hCSrow (k,liftJ ⟨j,hj⟩) i hxi hvi hno u hu
    change v≤4*(aTh N*2^j) at he
    linarith
  have hlevel := light_far_levels (aTh N) (v/4) hA0 m P (by linarith) hcover
  have heq : (∑ j∈range m,if P j then aTh N*2^j else 0)=
      ∑ j : Fin m,if InBalls ((10+4*logScale N^2+4*Cf)*y) (Cs k j) (w i).1 then aTh N*2^j.val else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [P,j.isLt]
  rw [heq] at hlevel
  change v≤_
  linarith

end ChaosF.Proofs
