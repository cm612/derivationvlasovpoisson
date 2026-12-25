module
public import ChaosF.Section4.Proofs.ContactIntegrability

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

/-- Translate and restrict a collision-free physical system. -/
theorem contact_system_restrict {N : ℕ} (ζ : ℝ→ℝ) (ε tf s t : ℝ) (γ : ℝ→Config N)
    (hs : 0≤s) (hst : s≤t) (ht : t≤tf)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) :
    Sparse.IsSystem ζ ε Finset.univ 0 (t-s) (fun u=>γ (s+u)) (fun _ _=>0) := by
  have hm : MapsTo (fun u : ℝ=>s+u) (Icc 0 (t-s)) (Icc 0 tf) :=
    fun u hu=>⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine ⟨?_,?_,?_,fun i hi=>continuousOn_const⟩
  · intro u hu i hi j hj hij
    exact hS.distinct (s+u) (hm hu) i hi j hj hij
  · intro i hi u hu
    have hd : HasDerivWithinAt (fun w : ℝ=>s+w) 1 (Icc 0 (t-s)) u :=
      ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    have h := (hS.position i hi (s+u) (hm hu)).scomp u hd hm
    simpa [Function.comp_def] using h
  · intro i hi u hu
    have hd : HasDerivWithinAt (fun w : ℝ=>s+w) 1 (Icc 0 (t-s)) u :=
      ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    have h := (hS.velocity i hi (s+u) (hm hu)).scomp u hd hm
    simpa [Function.comp_def] using h

theorem contact_ext_restrict {N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (tf s t : ℝ) (γ : ℝ→Config N) (U : Finset (Fin N))
    (hs : 0≤s) (hst : s≤t) (ht : t≤tf)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0)) :
    (∫ u in (0:ℝ)..(t-s),contactExtSum ζ ε U (fun w=>γ (s+w)) u)≤
      ∫ u in (0:ℝ)..tf,contactExtSum ζ ε U γ u := by
  have hi : IntervalIntegrable (contactExtSum ζ ε U γ) volume 0 tf := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hs.trans (hst.trans ht))]
    exact continuousOn_finsetSum _ fun i _=>(contact_acc_cont ζ hζ ε hε tf γ hS U i).norm
  change (∫ u in (0:ℝ)..(t-s),contactExtSum ζ ε U γ (s+u))≤_
  rw [intervalIntegral.integral_comp_add_left]
  have he : s+(t-s)=t := by ring
  rw [add_zero,he]
  exact intervalIntegral.integral_mono_interval hs hst ht
    (ae_of_all _ fun u=>Finset.sum_nonneg fun i hi=>norm_nonneg _) hi

/-- Work data on a shorter, translated step with the same fixed terminal
set and the same speed unit, cardinality bound and horizon allowance.
The sharp exterior integral only decreases. -/
theorem contact_work_restrict {N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (P : Work.Pars)
    (Δ C : ℝ) (D : ℕ) (U : Finset (Fin N)) (γ : ℝ→Config N)
    (tf s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤tf)
    (hData : Work.Data ζ P Δ C D U (fun _=>0) γ tf) :
    Work.Data ζ P Δ C D U (fun _=>0) (fun u=>γ (s+u)) (t-s) := by
  have hε := hData.pos.2.1
  have hm : MapsTo (fun u : ℝ=>s+u) (Icc 0 (t-s)) (Icc 0 tf) :=
    fun u hu=>⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ht' : 0≤t-s := sub_nonneg.mpr hst
  have hExt := contact_ext_restrict ζ hζ P.ε hε tf s t γ U hs hst ht hData.system
  have hext : (∫ u in (0:ℝ)..(t-s),∑ i∈U,‖Work.acc ζ P.ε U (γ (s+u)) i‖)≤C*P.k*P.U :=
    hExt.trans hData.exterior
  refine ⟨hData.pos,hData.poly,hData.card,hData.small,
    ⟨ht',by linarith [hData.horizon.2.1],hData.horizon.2.2⟩,
    contact_system_restrict ζ P.ε tf s t γ hs hst ht hData.system,
    fun i u hu=>hData.box i (s+u) (hm hu),hext,?_,?_,hData.outside_small⟩
  · have he : (∫ u in (0:ℝ)..(t-s),∑ i∈Sparse.members U (fun _=>0) u,
          ‖Work.acc ζ P.ε (Sparse.members U (fun _=>0) u) (γ (s+u)) i‖) =
        ∫ u in (0:ℝ)..(t-s),∑ i∈U,‖Work.acc ζ P.ε U (γ (s+u)) i‖ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht'] at hu
      simp [Sparse.members,hu.1]
    rw [he]
    exact hext
  · intro i hi t₁ ht₁ t₂ ht₂
    have h1 := hm ht₁
    have h2 : s+t₂∈Icc (s+t₁) tf := ⟨add_le_add_right ht₂.1 _,by linarith [ht₂.2]⟩
    let f := fun u=>∑ l∈Finset.univ.filter (fun l=>l∉U),
      ((1+‖(γ u i).1-(γ u l).1‖/P.ε)^3)⁻¹
    change (∫ u in t₁..t₂,f (s+u))≤_
    rw [intervalIntegral.integral_comp_add_left]
    exact (hData.outside i hi (s+t₁) h1 (s+t₂) h2).trans_eq (by ring)

end ChaosF.Proofs
