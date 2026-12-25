# EcS progress notes
Done (Task 1 + flow modification), all axioms standard:
- EcSVarInt: ecs_continuousAt_var_interval (moving endpoints DCT), ecs_kpBd_inner_cont
- EcSPhaseCont: ecs_kpC_fderiv_joint (WKernel, joint in (t,s,x))
- EcSKp10Deriv: ecs_kp10_hasFDerivAt, ecs_kp10_J_cont
- EcSPkernelGrad: ecs_kp10_fderiv_joint
- EcSPkernelJoint: ecs_Pkernel_fderiv_joint (ContinuousOn on soft box, N>=1)
- EcSFlowMod: ecsModFlow, ecs_measurableSet_free, ecs_measurable_uncurry_flowMod, ecs_isRieszParticleFlow_mod
In progress:
- EcSPhysDeriv: explicit r-derivative of Pkernel N r t (Phi 0 r z)(Phi 0 r z')
- EcSPhysDeriv: ecs_physKernel_hasDerivWithinAt_formula (explicit r-derivative, soft box)
- EcSPhysGrad: ecs_physP_fderiv_cont_t, ecs_physKernel_formula_cont_t, ecs_derivWithin_physKernel_eq (needs [IsProbabilityMeasure (vlasovMeasure f 0)])
- EcSQuadCont: ecs_cont_integral_mul, ecs_cont_pairing, ecs_Pk_contOn_t, ecsQdiff, ecs_proj_cont, ecs_kernelPairing_cont
- EcSCont: ecs_quad_pair_cont, ecs_free_cont, ecs_force_cont, ecs_hCont (Task 2 DONE, axioms std)
- EcSQuadMeas: ecs_hQuadMeas (Task 3b DONE)
- EcSTransfer: ecsModSetup D (= D with S := ecsModFlow), ecs_stoppedRemainder_transfer (ExactCoulombStoppedRemainderSmall (ecsModSetup D) T γ -> ... D T γ) (Task 5 transfer DONE)
Remaining analytic inputs for D' = ecsModSetup D: hFTC, hQint (via ECAssembly hQsplit: full quad = -(disc+trunc)), hInts (EcFixedPathIntegrable), hDiscMeas, hJointMeas; hInc/hRes/hQuadTruncSup/hQuadDiscSup do not mention S (for E^trunc / quad kernels) -- check hRes (DiscTransportTerm) before reuse.
STATUS (partial): done = hCont (ecs_hCont), hQuadMeas (ecs_hQuadMeas), transfer (ecs_stoppedRemainder_transfer), plus Task 1 files.
NOT done: hFTC (ExactCoulombPkernelPathFTC along collision-free paths), hQint (reduces to hQsplit in ECAssembly + path integrability of trunc/disc quadratic), hInts (EcFixedPathIntegrable, needs continuity of rieszParticleField along paths), hDiscMeas (needs E^disc continuity in t for D'), hJointMeas, transfers of hInc/hRes/hQuadTruncSup/hQuadDiscSup to ecsModSetup D (S-free except hRes via a.e. lintegral), ecs_identity.
## EcT (new writer)
- EcTPath (Task 1 DONE, compiles): ect_rieszKernel_continuousAt, ect_traj_continuous (h : IsRieszParticleFlow α S) (hZ0 : IsCollisionFree Z0) : Continuous (fun u => S u Z0), ect_traj_collisionFree, ect_position_continuous, ect_pair_kernel_continuous (h : IsRieszParticleFlow β S) ... : Continuous (fun u => rieszKernel α (x_i - x_j)), ect_field_continuous : Continuous (fun u => rieszParticleField α (S u Z0))
