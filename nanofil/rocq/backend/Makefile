# Build the Gallina backend (docs/gallina-backend.md).
#   make            compile, extract, link ./nanofil-backend
#   make clean
# Needs rocq, the Rocq stdlib, ocamlfind and zarith (nix/backend.nix).
#
# The backend imports the model's definitions and soundness theorems
# (../theories). Only the model files it imports are compiled, each with
# its own imports, so a build does not wait for the Iris program-logic
# proofs; a model file that is already compiled is not compiled again.
# Each file's time is printed.
FLAGS = -R ../theories Nanofil -R . Backend
SOURCES = $(shell grep '\.v$$' _RocqProject)

# The integer semantics of the emitted x86-64 (docs/gallina-backend.md),
# in the order the files import each other.
AMD64 = Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Xmm Amd64Total \
  Amd64DivisionCode Amd64Division Amd64Frame Amd64Layout Amd64DivisionStep Amd64Checks \
  Amd64Flight Amd64RawLoad Amd64RawStore Amd64Access Amd64Fused Amd64AccessExamples \
  Amd64Flow Amd64PointerCheck Amd64Reload Amd64Aux Amd64Shadow Amd64Ensure Amd64Barrier \
  Amd64Publish Amd64ShadowRead Amd64Published Amd64Origin Amd64Atomic Amd64PointerExamples \
  Amd64PointerLoad Amd64StoreFrame Amd64StoreContracts Amd64Failure Amd64FailAccess \
  Amd64StoreEffects Amd64PointerStore Amd64AtomicSlot Amd64AtomicAccess Amd64IR \
  Amd64StoreWitness Amd64Labels Amd64AllocatedLabels Amd64Pair Amd64AtomicPair \
  Amd64RoundTrip Amd64RoundTripWitness Amd64ReusedEvidence Amd64Reused Amd64ReusedExamples \
  Amd64EncodeLabels Amd64Covering Amd64IntegerPair Amd64ReusedCheck Amd64PointerSpan \
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPair Amd64AllocatedConst \
  Amd64Callee Amd64AllocatedLoad Amd64AllocatedStore Amd64AllocatedPointerLoad \
  Amd64AllocatedReload Amd64AllocatedPublish Amd64AllocatedReused \
  Amd64AllocatedPointerStore Amd64AllocatedAtomicLoad Amd64AllocatedExamples \
  Amd64BlockNames Amd64AllocatedAtomicStore Amd64AllocatedState Amd64AllocatedLayout \
  Amd64AllocatedSpill Amd64Survives Amd64FlightAdd Amd64FlightIndex Amd64FlightSub Amd64FlightPair Amd64AllocatedOrigin \
  Amd64PanicLink Amd64Poll Amd64FullCheck Amd64FullCheckSemantics Amd64FullCheckReached \
  Amd64Lowering Amd64AllocatedPool \
  Amd64AllocatedFrame Amd64AllocatedDefs \
  Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix Amd64Setjmp Amd64SetjmpLayout Amd64SetjmpWrites Amd64SetjmpRestore Amd64AllocatedFailure \
  Amd64FlightFailure Amd64FunctionStore Amd64FunctionStoreExamples Amd64AllocatedChoice \
  Amd64AllocatedAgreement Amd64AllocatedSlice Amd64AllocatedSpillExample Amd64ReusedPlan \
  Amd64ReusedFunction Amd64Walkthrough Amd64ReusedStack Amd64AllocatedAhead Amd64Deferred \
  Amd64AheadExamples Amd64AllocatedCollision Amd64AllocatedReuseSlot Amd64AllocatedRanges \
  Amd64AllocatedOffsets Amd64AllocatedOverlap Amd64ReusePosition Amd64AllocatedTouches \
  Amd64ReuseRun Amd64ReuseRunExamples Amd64CheckedPlan Amd64ReuseEnter Amd64FlightSeparate \
  Amd64FlightHome Amd64FlightMemory Amd64FlightStore Amd64FlightAtomicLoad \
  Amd64FlightStoreExamples Amd64AllocatedPoints Amd64AllocatedCoverage \
  Amd64AllocatedActive Amd64AllocatedActiveExample Amd64AllocatedAfter \
  Amd64AllocatedAfterExample Amd64SelectedAccess Amd64ReuseCursor Amd64ReuseReach \
  Amd64ReservedNames Amd64AllocatedClasses Amd64FlightIndexExamples Amd64FlightSubExamples \
  Amd64ReuseReachExamples Amd64AllocatedDestination Amd64CheckedSlice Amd64Guarded \
  Amd64HalfReach Amd64ReachedInteger Amd64Gimso Amd64ReachedPointer Amd64HalfReachExamples \
  Amd64GimsoExamples Amd64SharedLowers Amd64SharedExamples Amd64Compiled \
  Amd64CompiledExamples Amd64FlightGuard Amd64FlightGuardExamples Amd64CompiledSetup \
  Amd64CompiledSetupExamples Amd64Procedure Amd64ProcedureExamples Amd64ProcedureIR \
  Amd64ProcedureRoundTrip Amd64ProcedureBounds Amd64ProcedureAgreement Amd64RawAuthority \
  Amd64ProcedureTripIR Amd64PairedLines Amd64CompiledAccess Amd64RawAuthorityExamples \
  Amd64ProcedureTripTrace Amd64ReuseAgreementPath Amd64ReuseAgreement \
  Amd64ReuseAgreementSite Amd64CmpXchgIR Amd64CmpXchg Amd64CmpXchgAllocated \
  Amd64CmpXchgPair Amd64PointerCas Amd64PointerCasPair Amd64CmpXchgExamples \
  Amd64CmpXchgReached Amd64PointerCasExamples Amd64CmpXchgFlight Amd64PointerCasWitness \
  Amd64ProcedureLoop Amd64ProcedureLoopExamples Amd64ProcedureFlow Amd64PointerCasReached \
  Amd64ProcedureGuard Amd64ProcedureCompiled Amd64LoopTrace Amd64LoopPredecessor \
  Amd64LoopGuard Amd64ProcedureLoopCount \
  Amd64LoopOperand Amd64LoopOperandStep Amd64LoopAccess \
  Amd64ProcedureLoopIR Amd64CompiledTrace Amd64LoopPointerEntry Amd64LoopPointerVisit \
  Amd64LoopPointerPath Amd64LoopPointerLoad Amd64LoopPointerExamples Amd64NativePolicy \
  Amd64ProcedureLoopIRGuard Amd64LoopPointerTransfer Amd64LoopPointerAtomic \
  Amd64NativeOperand Amd64LoopTraceExamples Amd64LoopAttempt Amd64LoopAttemptOperand \
  Amd64LoopAttemptExamples Amd64NativeSite Amd64NativeCompilation Amd64ProcedureLoopPoll \
  Amd64LoopPointerInvariant Amd64LoopPointerReload Amd64LoopPointerStore \
  Amd64LoopPointerWitness Amd64TraceDeterminism Amd64TraceCount Amd64NativeHeader \
  Amd64NativeTransfer Amd64AtomicAttempt Amd64NativeAtomic Amd64StackAtomic \
  Amd64StackOperand Amd64NativeTransferStack Amd64NativeStack Amd64NativeRenew \
  Amd64NativeReadBack Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan \
  Amd64NativeReuseSites Amd64NativeReusePolicy Amd64NativeReuseTransfer \
  Amd64PointerReadAttemptState Amd64PointerReadAttemptStep Amd64PointerReadAttemptEntry \
  Amd64PointerReadAttempt Amd64NativeReuseFlight Amd64NativeReusePointer \
  Amd64NativeReuseReads Amd64PointerReadAttemptExamples Amd64NativeReuseReadTransfer \
  Amd64PointerStoreAttemptEntry Amd64PointerStoreAttemptReload \
  Amd64PointerStoreAttemptWrite Amd64PointerStoreAttempt Amd64NativeUses \
  Amd64NativeGuarantee Amd64NativeReuseExample Amd64NativeReuseExampleEntry \
  Amd64NativeEntry Amd64NativeReadBackEntry Amd64NativeObject Amd64LocalAccess \
  Amd64LocalAccessSource Amd64LocalAccessLayout Amd64StaticUses Amd64StaticUsesReuse \
  Amd64NativeCaller Amd64ScalarMove Amd64StaticUsesHull Amd64StaticUsesHistory \
  Amd64StaticUsesTransfer Amd64StaticUsesKinds Amd64StaticUsesIndex Amd64NativeLoopEntry \
  Amd64NativeLoopEntryExamples Amd64LocalAccessGuard Amd64LocalAccessOperand \
  Amd64NativeHeap Amd64LocalAccessPointer Amd64LocalAccessKinds Amd64LocalAccessSite \
  Amd64StaticUsesSelect Amd64StaticUsesLines Amd64NativeLoopHeap Amd64LocalAccessExamples \
  Amd64StaticUsesMap Amd64StaticUsesMappedX87 Amd64StaticUsesMappedReuse \
  Amd64NativeLoopHeapExamples Amd64X87 Amd64StaticUsesMappedKind Amd64StaticUsesMappedHeap \
  Amd64StaticUsesMappedLocal Amd64StaticUsesMapped Amd64ControlTargets Amd64ControlEntry \
  Amd64ControlPointer Amd64ControlExamples Amd64StaticUsesLookup Amd64StaticUsesReport \
  Amd64StaticUsesExamples Amd64X87Setup Amd64X87Operand Amd64X87Heap \
  Amd64StaticUsesReasons Amd64LocalAccessSeparate Amd64LocalAccessPreserve \
  Amd64LocalAccessAttempts Amd64LocalAccessX87 Amd64LocalAccessSafety Amd64StaticUsesOrder \
  Amd64StaticUsesIntervals Amd64StaticUsesDisjoint Amd64CompiledMemory \
  Amd64ProcedureExtended Amd64ProcedureExtendedIR Amd64AuditState Amd64AuditFacts \
  Amd64AuditTransfer Amd64AuditLines Amd64AuditGuard Amd64AuditFindGuard Amd64AuditWorld \
  Amd64AuditDecode Amd64AuditEffect Amd64AuditClaims Amd64AuditSpans Amd64AuditAccess \
  Amd64AuditDecodeProof Amd64AuditTable Amd64AuditInfer Amd64AuditRegisters \
  Amd64AuditGuardExamples Amd64AuditEffectProof Amd64AuditWords Amd64AuditPermit \
  Amd64AuditControl Amd64AuditControlExamples Amd64AuditDecodeExamples \
  Amd64AuditWordsExamples Amd64StaticUsesReverse Amd64AuditCheck Amd64AuditRun \
  Amd64AuditExamples Amd64AuditLast Amd64AuditABI Amd64AuditABIRun Amd64AuditOperand \
  Amd64AuditOperandProof Amd64AuditOperandExamples Amd64AuditABIExamples \
  Amd64AuditInterface Amd64AuditDiagnostic Amd64AuditX87 Amd64AuditX87Examples Amd64AuditInteger Amd64AuditScale \
  Amd64AuditArithmetic \
  Amd64AuditCompiler Amd64AuditExplain Amd64AuditExplainExamples Amd64AuditRefusal \
  Amd64AuditRefusalExamples Amd64AuditProcedureExplain Amd64AuditCompilerExplain \
  Amd64AuditCompilerExplainExamples Amd64AuditBytes Amd64AuditCount Amd64AuditCountRuns \
  Amd64AuditNoWrite Amd64AuditCountDenied Amd64AuditPiece Amd64AuditModule \
  Amd64AuditModuleExamples Amd64AuditSafety Amd64AuditReport Amd64AuditTwoRoots \
  Amd64AuditTwoRootsExamples Amd64AuditArguments Amd64AuditIncoming Amd64AuditIncomingRun \
  Amd64AuditIncomingCompiler Amd64AuditIncomingExamples Amd64AuditShadowSpan \
  Amd64AuditShadowLayout Amd64AuditShadowWord Amd64AuditShadowAttempt \
  Amd64AuditShadowMatch Amd64AuditShadowSelect Amd64AuditShadowRun Amd64AuditShadowABI \
  Amd64AuditDirect Amd64AuditDirectExamples Amd64AuditIncomingCaller Amd64AuditSelected \
  Amd64AuditShadowCompiler Amd64AuditShadowExamples Amd64AuditPointerArguments \
  Amd64AuditPointerView Amd64AuditPointerRun Amd64AuditPointerCompiler \
  Amd64AuditPointerExamples Amd64AuditPointerCaller Amd64AuditShadowCalls \
  Amd64AuditShadowFetch Amd64AuditShadowRoots Amd64AuditReadObligations \
  Amd64AuditDecodedRange Amd64AuditPointerSpill Amd64AuditLoadedGuard Amd64AuditLoadedRead \
  Amd64AuditPointerSelected Amd64AuditPointerSafety Amd64AuditContracts \
  Amd64AuditContractReport Amd64AuditContractExamples Amd64AuditContractSafety \
  Amd64AuditOptimized \
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck \
  Amd64FipModel Amd64FipVisits Amd64FipSafety Amd64FipCatalogue \
  Amd64FipCompiler Amd64FipRun Amd64FipExamples Amd64FipCaller \
  Amd64AuditDerefPlan Amd64AuditDerefCheck Amd64AuditDerefRun \
  Amd64AuditDerefCompiler Amd64AuditDerefInfer Amd64AuditDerefExamples \
  Amd64AuditDerefCaller Amd64AuditDerefAuthority Amd64AuditBlocked Amd64AuditDerefRuns \
  Amd64AuditGuardArrival Amd64AuditDerefDecision Amd64AuditDerefGrant \
  Amd64AuditDerefSafety Amd64AuditIndexed Amd64AuditIsolation Amd64AuditContractIndexed \
  Amd64AuditLocal Amd64AuditLocalCall Amd64AuditLocalInit Amd64AuditLocalStep \
  Amd64AuditLocalRun Amd64AuditLocalCompiler Amd64AuditLocalSource Amd64AuditLocalFrame \
  Amd64AuditLocalExamples Amd64AuditWriteLayout Amd64AuditWritePrefix \
  Amd64AuditWriteTracker Amd64AuditWriteTrackStep Amd64AuditWritePermission \
  Amd64AuditWriteEffects Amd64AuditWriteRun Amd64AuditWritePair Amd64AuditWriteCompiler \
  Amd64AuditWriteSafety Amd64AuditWriteExamples Amd64AuditWriteCaller Amd64AuditWriteRuns \
  Amd64AuditWriteContract Amd64AuditAlloc Amd64AuditAllocFresh Amd64AuditAllocWorld \
  Amd64AuditAllocOriginal Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep \
  Amd64AuditAllocRun Amd64AuditAllocCompiler Amd64AuditAllocExamples \
  Amd64AuditAllocWitness Amd64Location Amd64CursorPermission Amd64CursorFrame \
  Amd64LocationChoice Amd64LocationAgreement Amd64ByteFamily Amd64CursorTransfer \
  Amd64LocationPressure Amd64LocationSetup Amd64LocationCheck Amd64AuditAt \
  Amd64ByteCertificate Amd64CursorLocation Amd64ByteSource Amd64SequencePath \
  Amd64SequenceTable Amd64SequenceControl Amd64SequenceLine Amd64SequenceAudit \
  Amd64SequenceInfer Amd64SequenceByte Amd64SequenceCheck Amd64SequenceExamples \
  Amd64SequenceFault Amd64CursorByte Amd64LocationSelected Amd64LocationByte \
  Amd64CursorByteTransfer Amd64Readback Amd64ReadbackCheck Amd64LocationPermission \
  Amd64CursorPressure Amd64ByteIR Amd64ByteIRSteps Amd64ByteIRResult Amd64ByteIRCaller \
  Amd64LocationDecision Amd64AuditArea Amd64ReadbackStep Amd64ReadbackRun \
  Amd64ByteIRSource Amd64ByteIRExamples Amd64ByteIRUnmapped Amd64ReadbackByte \
  Amd64LocationEntry Amd64CursorExamples Amd64ReadbackMemory Amd64CursorProgress \
  Amd64CursorByteProgress Amd64LocationReporter Amd64CursorByteFault Amd64LocationSpills \
  Amd64LocationMutations Amd64Observation Amd64ReadbackTrace Amd64CursorBlocked \
  Amd64ByteAgreement Amd64CursorLoop Amd64ByteAttempt Amd64ReadbackExamples \
  Amd64ByteDenial Amd64ReadbackAlternate Amd64ByteFault Amd64ReadbackRuns \
  Amd64ByteLowering Amd64ByteOpenReuse Amd64ByteOpenItems Amd64ByteOpenLookup \
  Amd64ByteOpenSource Amd64ByteOpenEmit Amd64ByteOpenRun Amd64ByteOpenCall \
  Amd64ByteOpenExamples Amd64ByteOpenLowering Amd64CursorLoopLocations \
  Amd64CursorLoopAccess Amd64CursorLoopPoll Amd64CursorLoopVisits Amd64CursorRules \
  Amd64CursorSuggest Amd64CursorClaims Amd64CursorAudit Amd64CursorEntry Amd64CursorScan \
  Amd64CursorFile Amd64CursorReport Amd64CursorHull Amd64CursorBranch Amd64CursorLoopEntry \
  Amd64CursorLoopReturn Amd64CursorLoopExamples Amd64PressureFamily \
  Amd64PressureCertificate Amd64PressureLocations Amd64CursorEvidence Amd64CursorVisit \
  Amd64CursorVisitExamples Amd64CursorFileVisit Amd64CursorConvergence Amd64PressureIR \
  Amd64PressureReadback Amd64PressureSlot Amd64PressureTests Amd64PressureAgreement \
  Amd64CursorHullFault Amd64CursorWitnesses Amd64CursorWitnessOrigin \
  Amd64CursorWitnessSafety Amd64CursorWitnessExamples Amd64CursorLoopSpacing \
  Amd64CursorLoopCount Amd64CursorLoopTrace Amd64CursorLoopDenied Amd64FipHistory \
  Amd64FipPermission Amd64GetterLayout Amd64GetterCache Amd64GetterLeaf Amd64GetterCall \
  Amd64KnownBranch Amd64KnownBranchExamples Amd64FipRoots Amd64FipProfiles \
  Amd64FipPositions Amd64FipNested Amd64FipProtection Amd64FipDirectory Amd64FipChecked \
  Amd64FipArguments Amd64FipStride Amd64FipPairs Amd64FipRefusals Amd64CursorRoot \
  Amd64AllocCursor Amd64AllocCursorEntry Amd64AllocCursorScan Amd64AllocCursorFile \
  Amd64AllocCursorReport Amd64AllocCursorCompiler Amd64AllocCursorExamples \
  Amd64AllocCursorSite Amd64AllocCursorRows Amd64AllocCursorSites Amd64AllocCursorDetails \
  Amd64AllocCursorDetailExamples Amd64AllocCursorCaller Amd64AllocCursorRun \
  Amd64GetterWorld Amd64GetterCheck Amd64GetterVisits Amd64GetterSafety \
  Amd64GetterCompiler Amd64GetterExamples Amd64GetterCaller Amd64CallReport \
  Amd64FipEndpoint Amd64FipRegion Amd64FipStoreExit Amd64FipStoreCall Amd64FipStoreRead \
  Amd64FipStoreResult Amd64FipStoreTrace Amd64FipStoreCases Amd64Release Amd64ReleaseWorld \
  Amd64ReleaseOriginal Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory \
  Amd64ReleaseTransfer Amd64ReleaseAfter Amd64ReleaseRun Amd64ReleaseSafety \
  Amd64ReleaseFile Amd64ReleaseCompiler Amd64ReleaseExamples Amd64ReleaseSuffix \
  Amd64ReleaseContinuation Amd64ReleaseSuffixFile Amd64ReleaseDisjoint Amd64FipLiteral \
  Amd64FipInferAt Amd64FipLiteralTable Amd64FipLiteralResult Amd64FipLiteralRun \
  Amd64FipAlias Amd64FipParity Amd64GetterCold Amd64GetterColdPath Amd64GetterColdVisit \
  Amd64GetterColdABI Amd64GetterColdRun Amd64GetterColdMemory Amd64GetterColdResume \
  Amd64GetterExecution Amd64GetterSetup Amd64GetterSetupCompiler Amd64GetterSetupCaller \
  Amd64FrameProgress Amd64PressurePath Amd64PressureEntry Amd64EmitListing \
  Amd64EmitTable Amd64EmitLinear \
  Amd64EmitReuse Amd64EmitStable Amd64EmitWords Amd64EmitBlock Amd64EmitLimits \
  Amd64EmitSafety Amd64EmitExamples Amd64EmitPath Amd64EmitLocal Amd64EmitChain \
  Amd64EmitSpan Amd64EmitGuard Amd64EmitGuardExample Amd64EmitRegisters \
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64EmitRanges Amd64PatchPlan \
  Amd64PatchBlocks Amd64PatchLive Amd64PatchAllocate Amd64PatchBody Amd64PatchCode \
  Amd64EmitBounds Amd64EmitEnd Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore \
  Amd64EmitPair Amd64PatchPath Amd64PatchCertificate Amd64EmitValidate Amd64PatchTests \
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64EmitOrder Amd64MovesPlan \
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64MovesCode Amd64EmitWordStep \
  Amd64EmitWordRun Amd64EmitBuffer Amd64MovesSupport Amd64MovesCertificate \
  Amd64MovesReflect Amd64MovesExact Amd64MovesTests Amd64MovesIR Amd64BufferCaller \
  Amd64EmitWalk Amd64EmitWalkABI Amd64BufferEntry Amd64BufferGuard Amd64BufferExit \
  Amd64BufferReport Amd64BufferImage Amd64MoveWalk Amd64MovesRun Amd64EmitAttempts \
  Amd64MovesFault Amd64BufferModule Amd64MovesLowering Amd64BufferExample \
  Amd64MovesExample Amd64Overlay Amd64OverlayValid Amd64OverlayInsert Amd64OverlayPrepare \
  Amd64OverlayPipeline Amd64OverlayNames Amd64OverlayReuse Amd64OverlayRenew \
  Amd64OverlayNarrow Amd64OverlaySchedule Amd64OverlayFinal Amd64OverlayFuse \
  Amd64OverlayFrame Amd64OverlayBlocks Amd64OverlayLive Amd64OverlayAllocate \
  Amd64OverlayCode Amd64OverlayTable Amd64OverlayCertificate Amd64OverlayCompiler \
  Amd64TwinWords Amd64TwinValid Amd64EmitHalf Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks \
  Amd64TwinLive Amd64TwinWeights Amd64TwinIntervals Amd64TwinAllocate Amd64TwinLayout \
  Amd64TwinBody Amd64TwinCode Amd64TwinEntry Amd64TwinDistance Amd64EmitGuardStore \
  Amd64TwinStores Amd64TwinTable Amd64TwinCertificate Amd64TwinTests Amd64TwinReuse \
  Amd64TwinRenew Amd64TwinNarrow Amd64TwinFinal Amd64EmitChoice Amd64TwinCompiler \
  Amd64EmitTrial Amd64TwinTrials Amd64ScheduleLayout Amd64WriteChecks Amd64WriteSchedule \
  Amd64WriteFuse Amd64WritePlan Amd64WriteNumbers Amd64WriteClasses Amd64WriteBlocks \
  Amd64WriteLayout Amd64WriteBody Amd64WriteContext Amd64WriteKinds Amd64WriteCode \
  Amd64EmitLinks Amd64EmitGraph Amd64EmitJump Amd64WriteHandlers Amd64WriteRepeat \
  Amd64WriteTable Amd64WriteCertificate Amd64WriteCompiler Amd64WriteTests Amd64CopyLoop \
  Amd64CopyEvidence Amd64CopySites Amd64CopyValid Amd64CopyFuse Amd64EmitSort \
  Amd64CopyLive Amd64CopyTouches Amd64CopySlots Amd64CopyPlan Amd64CopyBlocks \
  Amd64CopyRegisters Amd64CopyWeights Amd64CopyIntervals Amd64CopyAllocate Amd64CopyBody \
  Amd64CopyCode Amd64EmitBranch Amd64CopyEntry Amd64CopyBackedge Amd64CopyGuard \
  Amd64CopyGraph Amd64CopyCertificate Amd64CopyTests Amd64CopyIRStep Amd64CopyIRCount \
  Amd64CopyIR Amd64EmitPrepared Amd64EmitPrivate Amd64EmitResume Amd64CopyCaller \
  Amd64CopyPositions Amd64CopyStart Amd64CopyBranch Amd64CopyDenied Amd64MoveRegisters \
  Amd64CopyData Amd64CopyFault Amd64EmitBranchWalk Amd64CopyCountdown Amd64CopyPoll \
  Amd64CopyReturn Amd64CopyTrips Amd64CopyLowering Amd64CopySample Amd64CopyExample \
  Amd64AuditWriteAccess Amd64Relay Amd64RelayValid Amd64RelayInsert Amd64RelayPre \
  Amd64RelayNames Amd64RelayDistance Amd64RelayHull Amd64RelayReuse Amd64RelayIndex \
  Amd64RelayRenew Amd64RelaySecond Amd64RelayNarrow Amd64RelayFinal Amd64RelayFuse \
  Amd64RelayLive Amd64RelayTouches Amd64RelayPlan Amd64RelayReads Amd64RelayBlocks \
  Amd64RelayWeights Amd64RelayRegisters Amd64RelayIntervals Amd64EmitColor Amd64RelayColor \
  Amd64RelayAllocate Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64EmitGuardWord \
  Amd64RelayEntry Amd64RelayEvidence Amd64RelayGuard Amd64RelayStores Amd64EmitTargets \
  Amd64RelayGraph Amd64RelayCertificate Amd64RelayCompiler Amd64RelayTests Amd64CountedIR \
  Amd64RelayPermission Amd64RelayIRStep Amd64RelayIR Amd64RelayCaller Amd64CountedNative \
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayStart Amd64RelayBranch Amd64RelayData \
  Amd64RelayTrips Amd64RelayFault Amd64RelayDenied Amd64RelayLowering Amd64CountedFuel \
  Amd64RelayBaseline Amd64RelayReference Amd64RelayEndToEnd Amd64RelayPreservation \
  Amd64RelayExample Amd64EmitAllocation Amd64EmitLiveness Amd64EmitExpand \
  Amd64EmitScope Amd64EmitHistory Amd64EmitPast Amd64EmitTest \
  Amd64EmitEdges Amd64EmitPools Amd64EmitFrame Amd64EmitBudget Amd64AuditArrival \
  Amd64EmitArrival Amd64EmitStack Amd64EmitIntegerLoad Amd64EmitIntegerStore \
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract \
  Amd64WordBudget Amd64EmitHomes Amd64WordState Amd64EmitKinds Amd64WordAddress \
  Amd64WordData Amd64EmitSequence Amd64EmitLayout Amd64EmitSetup \
  Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore \
  Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitInline \
  Amd64EmitOperand Amd64EmitSpanTest Amd64WordBody Amd64WordIncoming \
  Amd64EmitDestination Amd64EmitConditional Amd64EmitJumpRoute \
  Amd64WordControl Amd64EmitBlocks Amd64EmitSymbols Amd64EmitNames Amd64EmitAgreement \
  Amd64EmitFunction Amd64WordEmitter Amd64WordCompiler Amd64WordRecognize \
  Amd64WordProduce Amd64WordExamples Amd64WordModule Amd64EmitReads Amd64EmitSupply \
  Amd64WordReads Amd64WordAllocation Amd64EmitStorage Amd64WordPlan Amd64WordNames \
  Amd64WordLocal Amd64WordEncoding Amd64WordFusion Amd64WordTotal Amd64WordDecide \
  Amd64WordTotalExamples Amd64WordPieces Amd64EmitGraphLabels Amd64EmitObjectLabels \
  Amd64EmitDataLabels Amd64EmitGlobals Amd64WordFile Amd64WordCertificate \
  Amd64WordPipeline Amd64WordFileExamples Amd64Prepare Amd64WordCoverage Amd64WordRecheck \
  Amd64WordReport Amd64WordProbe Amd64EmitFusion Amd64EmitLimitUses Amd64EmitArguments \
  Amd64EmitResult Amd64EmitEffective Located LocatedRegisters LocatedAllocation LocatedLayoutExamples \
  LocatedLive LocatedNeed LocatedCuts LocatedSharedCaps LocatedEdges LocatedGraph LocatedScan LocatedBranch LocatedFlight \
  LocatedStages LocatedPrepare LocatedFuse LocatedAbi LocatedTransfer LocatedFrameDemand \
  LocatedMemory DroppedLimit LocatedGhost SelectTerms SelectProcedure Gimso SelectHeap SelectFunctionRoot SelectFootprint SelectRep SelectStack LocatedSlots LocatedCoverage \
  LocatedFloat LocatedResult LocatedBindings LocatedTyped LocatedSelectExample \
  SelectSegments SelectLayout SelectEdges SelectSegmentsExample Amd64File SelectEntryLabels SelectFile SelectFileExample \
  SelectFailures SelectTotal SelectNames SelectExternal SelectLocalSpace SelectRuntime SelectSavedVector Recycle SelectNestedExample SelectLocalReserve SelectRebind SelectPublication SelectRuntimePoll SelectPollExample SelectOverflowExample \
  BoxWitness BoxCalls BoxUpdates BoxHonest BoxReadback \
  SelectFragment SelectRun SelectRouting SelectCopy SelectMoves SelectFlight SelectShift SelectJump SelectReturn SelectWideReturn SelectNumericReturn SelectPointerLane SelectEntry SelectInstall SelectHomes SelectReservation SelectPacket SelectOutgoing SelectWire SelectRelease SelectCall SelectTransmit SelectGate \
  SelectDriver SelectTyped SelectDriverExample SelectForwardWindow SelectRetained SelectPoll SelectEnsure SelectBarrier SelectGetter SelectGetterExample SelectColdEntry SelectHelper SelectCold SelectFunctionGet \
  SelectLocalPath SelectLocalWitness \
  SelectLocalPrefix SelectLocalOrder SelectLocalInit SelectLocalState SelectLocalKeep SelectLocalStart SelectLocalJump SelectLocalSource SelectLocalWindow \
  SelectLocalZero SelectLocalBegin SelectLocalPublish SelectLocalAdvance SelectLocalGrant SelectLocalRoots SelectLocalApart SelectLocalRow SelectLocalPrivate SelectLocalRun \
  SelectLocalHomes SelectLocalFresh SelectLocalTrace SelectLocalAccess SelectLocalBinding SelectLocalCheck SelectLocalPayload SelectLocalWrite SelectLocalHeapWrite SelectLocalStore SelectLocalForm \
  SelectLocalPair SelectLocalPairSource SelectLocalPairStore SelectLocalShadow SelectLocalPointerStore SelectLocalRead SelectLocalAccessRun SelectLocalExample \
  SelectTouch SelectTouchExample SelectNullLoad SelectNullExample \
  SelectImportedReturn SelectWeak SelectGetterForm SelectImportedExample SelectGetterCall SelectAlias SelectGetterFrame SelectGetterResult SelectGetterRoots SelectGetterSetup SelectGetterRun \
  SelectStubGetter SelectStubGuard SelectStubReload SelectStubExample \
  SelectAllocate SelectAllocForm SelectAllocResult SelectAllocRun SelectAllocExample \
  SelectFramed SelectFramedExample SelectFramedCall SelectFreedExample SelectContext SelectAdmission \
  SelectProjection SelectNestedAdmission SelectPrefix SelectFramedSafety SelectRebase \
  SelectPrivatePacket \
  SelectScalar SelectSuspended SelectLiveness SelectOutermost SelectLifetime SelectReturnExample SelectFloatEntry SelectForwardTrace SelectForwardKeep LocatedEvidence SelectFlow SelectResult SelectBank SelectBankGrow SelectRest SelectReserved SelectInv SelectLocal SelectImportLane SelectDirect SelectCallee SelectCallRoots SelectDirectPacket SelectDirectSend SelectInvoke DirectStack \
  SelectSignature SelectFastSource SelectFastStep SelectFastTarget SelectFastCall SelectFastGuard SelectFastSetup SelectFastInvoke SelectFastForm SelectFastWindow SelectFastPrefix \
  SelectGenericSend SelectGenericSetup SelectGenericCaller SelectGenericEntry SelectGenericFrame SelectGenericInvoke SelectGenericJump SelectGenericLines \
  SelectGenericLive SelectGenericLocal SelectGenericPosition SelectGenericRead SelectGenericRoute SelectGenericShort SelectGenericStack SelectGenericStep SelectGenericWords SelectGenericArrive \
  SelectIndirectCall SelectIndirectWords SelectWidthExample SelectIndirectEntry SelectIndirectExit SelectIndirectFast SelectIndirectFrame SelectIndirectResume SelectIndirectRun SelectIndirectSetup SelectIndirectLocal SelectIndirectExample \
  SelectDynamicEntry SelectDynamicForm SelectDynamicReject SelectDynamicTarget SelectDynamicWindow SelectDynamicExample SelectNarrowExample SelectShortExample \
  SelectTrack SelectReleaseLocals SelectEndLocals SelectFileExit SelectLaneReturn SelectTuple SelectLongReturn SelectScope \
  SelectBridge SelectBridgeExample \
  SelectDataFlags SelectDataDecision SelectDataTest SelectDataGuard SelectDataPacket SelectDataFrame SelectDataExit SelectDataCall SelectDataSetup SelectDataRun \
  SelectSilentFlight SelectFamilies SelectRecursive SelectCallback SelectDataExample SelectTupleExample SelectPacketExample SelectLongPacket SelectFastExample SelectForwardExample SelectFunctionArgument SelectLocalGap SelectFunctionGetExample SelectWeakExample SelectFunctionStore SelectReturnSize SelectWindows SelectReport SelectHalf SelectGuard SelectRenew SelectAccessSource SelectAccessStep SelectLoadLine \
  SelectCallSupport \
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectLoadResult SelectLoadSegment SelectLoadForm SelectLoad SelectBranch SelectOperands \
  SelectStoreHeap SelectLiteral SelectStoreLine SelectStoreFrame SelectStoreForm SelectStoreResult \
  SelectStoreRetained SelectStoreSegment SelectStoreLinks SelectStore \
  SelectCasForm SelectCasLine SelectCasValue SelectCasFrame SelectCasTrace SelectCasResult SelectCasSegment SelectCas \
  SelectForwardUse SelectForwardAddress SelectForwardForm SelectForwardSite SelectForward \
  SelectLet SelectLetRoute SelectCompare SelectExtend SelectArith SelectALU SelectSpill SelectScratch SelectCount SelectIdentity SelectDivide SelectMemoryALU SelectThree SelectStaged SelectShortcut SelectLanes SelectFloat SelectTruncate \
  SelectLanePair SelectBinaryFloat SelectSign SelectParity \
  SelectSticky SelectSplit SelectSplitLet SelectUnsigned SelectSubtract SelectLimit SelectRestore \
  SelectOffset SelectCarry SelectFlightInputs SelectNoLower SelectAdjust SelectAddress SelectWiden SelectFlags SelectPredicate \
  SelectSpanBounds SelectSpanEnd SelectSpanGuard SelectSpanBranch SelectSpanRun SelectSpan SelectFence SelectFenceExample \
  SelectPanic SelectUnreachable SelectNotFunction SelectRejected \
  SelectMismatch SelectInline SelectAdapterCall SelectAdapterFrame SelectAdapterStep SelectAdapterExit \
  SelectAdapterRead SelectAdapterTail SelectAdapterBind SelectAdapterCopy SelectAdapterResume \
  SelectAdapterRoots SelectAdapterFinish SelectThunkBack SelectThunkBind SelectThunkFinish SelectAdapterReturn SelectAdapterExample SelectFloatLink \
  SelectGoto SelectPhi SelectPhiLiteral SelectPhiBindings SelectMoveLine SelectEval SelectMoveSchedule SelectMoveCells \
  SelectMoveBindings SelectMoveChecked SelectPhiMoves SelectPhiTable SelectMoveAgreement SelectPhiAgreement SelectPhiHomes \
  SelectMoveExamples SelectEdgeState SelectRoutes SelectFused SelectPair SelectConstPhi SelectRoots SelectDemand SelectTrace \
  SelectMap SelectMapStack SelectMapKeep SelectMapEntry SelectMapOuter SelectMapOrigin SelectMapBounds SelectMapChain \
  SelectAuxLayout SelectAuxIndex SelectAuxEntry SelectAuxKeep SelectAuxOrigin SelectAuxRow \
  SelectAuxPrivate SelectAuxCut SelectAuxLocal SelectAuxGetter SelectAuxDelivery \
  SelectMapPayload SelectMapMove SelectMapFlow SelectMapLocal SelectMapActive SelectMapHelper SelectMapPoll \
  SelectCollect SelectPollFrame SelectPollLayout SelectFrameEncoding SelectStoreHelper SelectStoreState SelectStoreSlow SelectStoreMoves \
  SelectStoreBarrier SelectStoreEnsure SelectStoreInterval SelectPollWindow SelectPollLinks SelectPollStep SelectPollDemand SelectPollRoots \
  SelectPollPath SelectPollRun \
  SelectShadow SelectShadowLine SelectShadowBranch SelectPointerRead SelectPointerWrite SelectPointerForm SelectPointerResult \
  SelectAuxSlot SelectPairWrite SelectShadowWrite SelectClearShadow SelectRootedReload \
  SelectClearForm SelectClearStep SelectClearTrace SelectClearAfter SelectClearPayload SelectClearSegment SelectClear \
  SelectAtomicUpdate SelectAtomicInvoke SelectAtomicArgs SelectAtomicStoreSetup SelectAtomicStoreFrame \
  SelectAtomicAfter SelectAtomicPayload SelectAtomicStoreExample \
  SelectAtomicRead SelectAtomicSetup SelectAtomicCall SelectAtomicFrame SelectAtomicRoots SelectAtomicDiagnostic \
  SelectCasExample \
  SelectShadowKeep SelectPointerLive SelectPointerDemand SelectPointerFrame SelectPointerSegment SelectPointerLoad \
  LocatedReplay LocatedReuse LocatedForward OpenIR LinkedIR LinkedExact LinkedRows SelectLocalFrame OpenLocated OpenReplay OpenSoundness OpenExample \
  SelectImportPacket SelectWideImport SelectImport SelectThunkExit SelectThunkRead SelectImportFrame SelectImportLive SelectImportResult SelectImportRoots \
  SelectImportResume SelectImportEntry SelectImportExit SelectOutsideCall SelectImportExample \
  SelectNine SelectLinkExample SelectStubSave SelectStubFrame SelectStubPrefix SelectStubRun \
  SelectMixed SelectMixedWire SelectMixedLoad SelectMixedBank SelectMixedSend SelectMixedCaller SelectMixedSave SelectMixedReload \
  SelectStubRoots SelectStubLive SelectImportSegment SelectOutsideForm SelectImportRun \
  SelectCrossHeap SelectCrossStack SelectCrossMap SelectCrossCaller SelectCrossEntry SelectCrossProtect SelectCrossArena SelectCrossRestore SelectCrossExit SelectCrossRun SelectCrossImage SelectCrossCut SelectCrossExample SelectCrossGap \
  SelectCrossEdge SelectCrossLinks SelectCrossLeaf SelectCrossPair \
  ImageViews ViewTransport \
  FunctionImage ImageBinding ImageSightings ImageLines ImageFold ImageBytes OverrideExample FoldExample FoldSend BoundExample \
  SharedLayout SharedBranches \
  ViewFiles ViewHonest ViewReady ViewRun ViewSites ViewGetter \
  ImageEnvironment ImageRows ImageRegistry ImageLinks ImageFixed ImageShift ImageCalls ImageGraft Service ImageServices ImageInventory ImageSymbols ImageDataLinks ViewEnvironment \
  HelloResidual \
  FileCuts ImageCore ImageAdmission ColdOrigin ColdPath ColdViews ColdLines ColdSteps ColdInit ColdVisit ViewCold \
  LockHeap LockPublish LockHelpers LockPath LockSites LockLinks LockReady LockRoots LockRequest LockReturn \
  AdapterFiles AdapterReady AdapterRun AdapterVisit AdapterMiss \
  ImageGetter BodyCheck OrdinaryCheck OrdinaryBound UniqueCheck StructureCheck \
  ImageAccess ImageDriver ImagePolicy ImageOpcode ImageRoutes ImageArms ImageSelection \
  PacketTransfer PacketCore LinkedPacket LinkedPacketExample PacketAdmission \
  ImageHistory ImagePoint ImagePush ImageEnter ImageSafety \
  OverrideReplay OverrideSites OverrideLinks OverrideRows OverrideSupply OverrideEntries \
  OverrideBranch OverrideArgument OverrideRequest OverrideDelivery OverrideFrame OverrideOutside OverridePair \
  ImageLibrary ImageLibraryLines ImageLibraryRow ImageFreeRow \
  ImageRedirectPacket ImageRedirectReturn ImageRedirectCall ImageRedirectSetup ImageRedirect ImageBound ImageOutside \
  ImageLocalBindings ImageGetterRow ImageGet ImageGetterBindings ImageGetterOwner ImageProvider ImageValue ImageOrdinary LockResolution \
  PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks PacketFirst PacketFacts PacketStates \
  PacketScan PacketEntry PacketAsk PacketTrace PacketIR PacketSeed PacketEnter PacketFrame PacketHeld PacketResident \
  PacketBody PacketSurvive PacketDelivery PacketReturn PacketReplay PacketInputs PacketAccounts PacketPost PacketRestore \
  PacketReceive PacketGetter PacketMode PacketExplain PacketProgress PacketPermission \
  PacketExit PacketHost PacketWitness PacketCuts LeafServices PacketSafety PacketNonleaf \
  ImageOrigin ImageOriginBody ImageEntering RootKind RootCut RootCredit RootPosition RootInstall RootEntry RootBridge RootReturn RootPaths RootProvider RootLeave RootServices RootPacket \
  RootWindow RootSnapshot LeafDriver LeafPlan LeafCuts LeafSafety \
  WideFixture WideHeap WidePost WideFrame WideReturn \
  RootFixture RootLast RootBoth ImageTwoCalls ImageReplay ImageOuterChain ImageEnteringTest SameFileVariadic LocalImage \
  RootSaved RootCarry RootScan RootPush RootRecovery RootTrace RootProtect RootRestore \
  RootSegment RootMoves RootDelivery RootFastReturn RootThunkReturn RootLocalReturn RootCallRow RootCallControl \
  SelectFree SelectFreeHeap SelectFreeStep SelectFreePacket SelectFreeResume SelectFreeExit SelectFreeCall SelectFreeExample \
  SelectBodyShim SelectBodyEntry SelectBodyExample SelectBodyClosed SelectBodyLink SelectVariadicObject SelectVariadicStep \
  SelectPromotion SelectVariadicDepth SelectNamedGetter SelectThunkCell SelectThunkPacket SelectVariadicSave SelectNamedSend SelectVariadicRoute \
  SelectSnapshotWords SelectSnapshotKeep SelectSnapshotArgs SelectSnapshotAccess SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotStack SelectSnapshotReceive \
  SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotHeader SelectSnapshotStage SelectSnapshotJump SelectSnapshotRun \
  SelectPromotionRoots SelectPromotionStart SelectThunkChain SelectSnapshotFrame SelectSnapshotLive SelectSnapshotLines SelectSnapshotSeed SelectSnapshotEnter \
  SelectNamedEntry SelectNamedFrame SelectNamedBody SelectNamedSpan SelectLibrary SelectNamedTarget SelectNamedRun \
  SelectPromotedFrame SelectPromotedRun \
  SelectLibraryRoom SelectLibraryLocals SelectLibrarySite SelectLibraryCell SelectLibraryWitness \
  SelectLibrarySpan SelectLibraryMachine SelectLibraryFrame SelectLibraryRun SelectLibraryExample SelectLibraryChecks SelectScopedExample \
  SelectFreeIndirect SelectFreeLocated SelectFreeDelivery SelectFreeFast SelectFreeLink \
  VariadicDiagnostic SelectCursorForm SelectCursorMoves SelectCursorRead \
  SelectCursorResult SelectCursorSite SelectCursorStep SelectSnapshot SelectCursorHeap SelectCursorCall \
  SelectCursorShadow SelectCursorPayload SelectCursorPointer SelectCursorScalar SelectLiteralCursor SelectLiteralControl SelectConsume SelectLongExample \
  InitialCaps InitialStep PrivateHeap LocalEffect Marked Flavours SelectReads Certified CertifiedShared \
  ImageBuild ImagePrivate PrivateControl Ownership Placement GetterReturn Resolution ReplayControl PlacementControl ResolutionControl \
  History Ledger ExitHistory ReturnRefund ThroughExit Lift ReturnCut Dispatch SameFileVariadicRow \
  ImageGlobals DirectInventory DirectEntry StackWindow StackObstruction LocalObstruction \
  DirectReturn DirectCall DirectProvider DirectProviderExample DirectPolicy DirectFrame DirectHistory DirectVisit DirectMachine DirectManifest \
  LibraryMixed LibraryOffer LibraryGeneric LibraryReceipt LibraryRegistered LibraryCut LibraryFree LibrarySegment LibraryTransmit \
  LibraryPacket LibraryBuffer \
  RootSendLinks RootSendRun RootLibraryPrefix RootLibraryPacket RootLibraryRows \
  RootLibraryFrame RootLibraryTransmit RootLibrary RootSendControl \
  DirectGetter DirectFunctionExample DirectSelect DirectLinks DirectCheck DirectPrefix DirectResources LibraryChoice LibraryEmpty LibrarySafety \
  DirectSafety DirectNarrow DirectGrants \
  BufferEntry BufferBody BufferCells BufferSize Receipt BufferReturn BufferCross Pointwise ThroughPacket NarrowReturn VoidReturn \
  BufferedOrigin BufferedEvent BufferedGetter BufferedVisit FastEvent GenericMiss AdapterLabel Refusal ImageExtended LocalTwin EntryCarry ImageSeparation ScopeCheck \
  NativeEntry Spine Push DirectCursor NativeDirect DirectUpgrade NativeCompatibility \
  DirectBuild Alias DirectControl DirectPoll StackPair LibraryPolarity LibraryNested LibraryVariadic \
  MachineReplay FastPair StaticCallback FastEntry FastFrame FastReplay Separate BindingTest MachineControl RelayFirst RelayControl \
  MissEntry BackingStep BackingCarry MissScan MissHeap MissBody FromMiss NoEntry HeaderHole Garbage MissControl \
  DirectNoLocals DirectNoLocalsBuild ColdPair ColdSafe ColdCallee GuardedLock \
  OriginLimits OriginScan OriginCore OriginAdmission NextChoice NamedRows NextBranch NextThrough \
  ProviderCursor ProviderResult ProviderDelivery \
  ProviderLoan ProviderRoot ProviderFinish ProviderTail ProviderReturn \
  ProviderFrames ProviderCollect ProviderOuter ProviderScan ProviderPrefix ProviderPromote ProviderOpen \
  ConvertedPrefix \
  ProviderPushed ProviderPrivate ProviderReceipt ProviderValues ProviderEnter ProviderBody \
  ConvertedValues ConvertedPath ConvertedEnter ConvertedResult PacketRun IndexedReport ConvertedDelivery ConvertedLeave \
  PacketVisit PacketManifest PacketChoice PacketSend PacketReceipt PacketAccess ProviderDriver PacketDriver PacketFast \
  PacketAccessChange PacketGuard PacketBridge PacketSegment PacketRow \
  Redirect DeliveryDesign DeliveryProof DeliveryGrant Returning DeliveryControl DirectFrameWitness DirectRoute BadDelivery \
  End HighCache \
  Hit HitMachine HitPush HitFrame HitReturn HitEntry HitCursor HitHandler HitControl \
  LocalNested LocalPush LocalPath LocalEnd LocalPop LocalWrite LocalBind LocalContinue LocalJump LocalEnter \
  LocalCore LocalLinked PrivateCalls LocalCounter LocalSite LocalRoot LocalOffer \
  LData LMachine LIR LPath LBank LRun LReady LPilot LGraph LReject LPremises LStacked LReuse \
  Joint AdapterShimControl LinkedStack LinkedFrames LinkedLoans LinkedRequests LinkedSupply PacketWords LibraryWords JointFiles JointWorld JointSpace JointEntry JointBase JointHeap JointLinks JointPublish \
  JointCopy JointPromote JointReturns JointHonest JointPacket JointDeliver JointServices JointCore \
  JointLoans JointInstance JointReplay JointExhaust ReturnControl ReturnRoutes \
  JointValues JointValueControl JointAlias \
  JointPolicy LiveReturn JointRoot JointBuildFacts JointAdapter JointStart JointCallProof JointAudit \
  MarkCall MarkRoute LiveCut JointReceipt JointPacketReceipt \
  GetterState GetterMatch GetterVisit JointStaying JointMoves \
  RawPlan RawReject PacketStatic PacketReady PacketStep \
  FlatSlots CallerCut SendCut ChosenCall PacketNamed FixedSend LiveRows \
  FastRoom FastStatic FastOffer FastCross FastRow \
  JointItems OutsideCases \
  JointSend JointSegment RowsAtCut RuntimePath FixedFree NamedRoutes \
  LocalLine FixedGetter JointFixed Fixed Join FixedExternal JointOpen \
  LocalGetterFacts LocalGetterHelper LocalGetterCold LocalGetterCall AdapterLocalGetter \
  OriginStack OriginFixed OriginTarget DirectChild PortableChildren JointVisits JointRemaining \
  PointerPlan PointerBinding PointerPath PointerStop PointerVisit PointerMiss PointerDestination \
  PointerRefusal PointerTarget PointerReady MissPacket PointerRuntime PointerRuntimeControl PointerChild PointerPacket PointerLeave \
  PointerForeign PointerHandlers JointAssembly \
  AdapterRows AdapterStart AdapterEntry AdapterCases RootSilent AdapterSplit AdapterLocal \
  RootResume RootLane RootTuple RootDirectWide RootBothExit RootPairExit RootPlainExit \
  RootEnd RootOuter RootBuffer RootTransport RootSavedWords RootBack RootBind RootCopy \
  RootConvert RootThunkFinish RootNested RootEndLocals RootDispatch AdapterReturn \
  RootStoreFrame RootStoreRetained \
  RootDemand RootAdvance RootLet RootAdd \
  ArrivalStack ArrivalSpace ArrivalArrays ArrivalMap ArrivalSetup RootArrival RootBody \
  RootPhiInput RootJump RootPhiMoves RootPhi RootPositionRows RootRoutes RootPlain \
  RootSlots RootInteger RootCounts RootMath RootReal \
  RootHelper RootHeld RootPollWindow RootPollRun RootPollPrepare \
  RootPollLines RootPollHelper RootPollEdge RootPollResume RootPollMap \
  RootUpdate \
  RootReuse RootAccessPath RootReport RootLoan RootAccessRun RootReadWindow RootReadFacts \
  RootUnreachable RootNullLoad RootTouch RootLoadSegment RootLoad RootLocalArrays RootLocalPrivate \
  RootLocalWrite RootLocalNext RootLocalStore RootLocalPointerStore RootLocalRead RootLocalAccess \
  RootSplitLet RootSplitConvert RootSpan \
  RootPollMoves RootPollCompose RootPolling RootSnapshotRow \
  RootArm RootCompare RootBranch \
  RootFramed RootGrant RootGrantRows RootAllocSetup RootAllocMoves RootAllocation AdapterAlloc \
  RootDeclarationGrant RootDeclaration AdapterDeclaration \
  RootStoreResult RootStoreSegment RootStore AdapterStore \
  RootCasResult RootCasSegment RootCas AdapterCas \
  RootForwardEvidence RootForward AdapterForward \
  RootAfter RootCursorHeap RootCursorCall RootCursorPointer RootCursorScalar RootConsume \
  RootPointerHomes RootPointerSegment RootAtomicSetup RootAtomicRead RootAtomicFrame RootAtomicCall \
  RootAtomicRoots RootPointerLoad AdapterPointerLoad \
  RootStoreState RootStoreHelper RootStoreSlow RootStoreMoves RootBarrier RootStoreBarrier \
  RootEnsure RootStoreEnsure RootStoreInterval RootClearAfter RootClearPayload \
  RootAtomicInvoke RootAtomicUpdate RootAtomicStoreFrame RootAtomicStoreSetup RootAtomicAfter RootAtomicPayload \
  RootClearSegment RootClear \
  AdapterExit FailureBoundary AdapterGuard AdapterLocals AdapterFrame \
  SplitSetup SplitProtect SplitRestore SplitMoves SplitDelivery SplitReturn AdapterCompiled \
  AdapterFinish AdapterPointer AdapterScalar AdapterWide \
  AdapterFreeSetup AdapterFreeResume \
  AdapterFreeExit AdapterFreeCall AdapterFreeReturn AdapterFreeSegment AdapterFree \
  JointGetter AdapterFast AdapterTarget AdapterPaid AdapterReceipt AdapterStack \
  AdapterRedirect AdapterPacket AdapterSend AdapterThunk AdapterNamed AdapterDispatchRows \
  RootCollect RootScanGetter RootGetSetup RootGetCall RootGetRun \
  RootFunction RootData RootReceive RootCross AdapterGetter AdapterComplete \
  LinkedSafety LinkedEquivalence LinkedControl \
  PairFiles PairLinks PairEntry PairDeliver PairRuntime PairControl PairReplay \
  EchoScalar Provider EchoFiles EchoLinks EchoEntry EchoRuntime EchoDeliver EchoControl EchoReplay ReplyControl ErrnoExample \
  ValueFiles ValueLinks ValueEntry ValueRuntime ValueDeliver ValueControl ValueReplay \
  LiveFiles LiveLinks LiveEntry LiveSlot LiveEffects LiveRuntime LiveDeliver LiveControl LiveReplay \
  PrivateLiteral LitNegative \
  ProviderHistory ProviderReply ProviderFast ProviderStale \
  ErrFiles ErrLinks ErrEntry ErrSlot ErrEffects ErrRuntime ErrDeliver ErrControl ErrReplay \
  LitFiles LitLinks LitEntry LitSlot LitEffects LitRuntime LitDeliver LitControl LitReplay \
  Inventory PrivateOwners OwnerControl LocalExclude \
  OutsideRow OutsideFast OutsideChoice OutsideReplay OutsideReply Room PacketShim Rows Sites SiteMarks Indirect \
  SelfFast ObjectWords ImageWords LocalWords WordImage WordControl VarImage VarControl \
  FastObject FastControl \
  LocalRule LocalTable LocalBad LocalRefusal \
  TwoBase TwoRows TwoDeliver TwoSuccess FreeBridge FreeRaw LivePointer \
  FixedActivation FixedAgreement FixedSender FixedPublic FixedLimits FixedScan FixedPosition FixedAnchor \
  FixedTransfer FixedPacket FixedInstalled FixedRead FixedLanding DoubleResult BTied SharedExit BLive \
  BufferedFrame BufferedSaved BufferedCut BufferedAdvance BufferedLet BufferedSlots \
  BufferedPositionRows BufferedPlain BufferedAdd BufferedInteger BufferedCounts BufferedMath \
  BufferedReal BufferedSpan BufferedSplitLet BufferedSplitConvert BufferedRows \
  BufferedBase BufferedAccess BufferedSegment BufferedSpace BufferedReadWindow BufferedScan BufferedLoan \
  BufferedPins BufferedHelper BufferedHeld BufferedPollPrepare BufferedFramed BufferedUpdate \
  Policy \
  BufferedPhiInput BufferedJump BufferedPhiMoves BufferedPhi BufferedUnreachable \
  BufferedNullLoad BufferedTouch BufferedLoad BufferedAtomicCall BufferedAtomicRoots BufferedPointerLoad \
  BufferedPollMoves BufferedPollRoots BufferedPollHelper BufferedPollEdge BufferedPollResume BufferedPollMap \
  BufferedPollCompose BufferedArm BufferedBranch \
  BufferedArrivalArrays BufferedLocalArrays BufferedLocalPrivate BufferedLocalWrite \
  BufferedEndLocals BufferedDeclarationGrant BufferedLocalNext BufferedDeclaration \
  BufferedLocalRead BufferedLocalStore BufferedLocalPointerStore BufferedLocalAccess \
  BufferedStoreFrame BufferedStoreRetained BufferedStore BufferedCas \
  BufferedForward BufferedArrivalSpace BufferedArrivalStack BufferedEntryArrays \
  BufferedArrivalMap BufferedArrivalSetup BufferedBody BufferedArrival \
  BufferedGrant BufferedAllocSetup BufferedAllocation BufferedSnapshotRow \
  BufferedPush BufferedInvoke BufferedEntryFunction BufferedCallRow \
  BufferedReturnRoots BufferedMoves BufferedResume BufferedTransport \
  BufferedBuffer BufferedLane BufferedTuple BufferedCopy \
  BufferedDirectWide BufferedThunkFinish BufferedConvert BufferedBothExit \
  BufferedNested BufferedPlainExit BufferedPairExit BufferedDispatch \
  BufferedFinish BufferedTail BufferedLinks BufferedResult \
  BufferedPop BufferedDelivery ProviderPop ProviderBottom BufferedReturn BufferedLeave \
  BufferedEnd BufferedOuter BufferedFixed \
  BufferedAfter BufferedCursorHeap BufferedCursorCall BufferedCursorPointer \
  BufferedCursorScalar BufferedConsume BufferedClearAfter BufferedClearPayload \
  BufferedStoreState BufferedStoreHelper BufferedStoreSlow BufferedStoreMoves \
  BufferedStoreBarrier BufferedStoreEnsure BufferedStoreInterval BufferedAtomicInvoke \
  BufferedAtomicStoreSetup BufferedAtomicStoreFrame BufferedAtomicUpdate BufferedAtomicPayload \
  BufferedClearSegment BufferedClear BufferedPolling PointerImage \
  MainFiles MainReplay MainCells MainSpace MainRoots MainHeap MainTables MainLaws \
  MainProtected EntryTarget MainRefusal Special \
  MainGrants MainLinks MainHonest MainAdmission MainDelivery MainSupply MainControls \
  LocalRootReplay LocalRootReturn EmptyBounds HandleHeader HandleCaptures \
  FixedWindow FixedOlder FixedRegistered FixedInside FixedPrivate FixedResume FixedStart \
  SetjmpNeighbour \
  BufferedChannel BufferedChildScan BufferedCollect BufferedData \
  BufferedEntryFast BufferedFunction BufferedGetCore BufferedGetSetup \
  BufferedInitial BufferedItems BufferedLibraryPrefix BufferedOlder \
  BufferedPaid BufferedPrefix BufferedProtect BufferedReceive \
  BufferedRecovery BufferedRegister BufferedSendRun BufferedSettle \
  BufferedSplitSetup BufferedSuspended BufferedTarget BufferedThunkReturn \
  BufferedTrace BufferedTransmit BufferedScalar BufferedChildFixed \
  BufferedScanGetter BufferedLocalGetterRow BufferedInstalled BufferedGuard \
  BufferedFreeSetup BufferedSplitRestore BufferedHandoff BufferedLibraryTransmit \
  BufferedCross BufferedHistory BufferedSplitMoves BufferedFreeResume BufferedLibraryPacket \
  BufferedSilent BufferedPointer BufferedSplitProtect BufferedSendLinks \
  BufferedSend BufferedWide BufferedChildTarget BufferedChildCore \
  BufferedGetCall BufferedSetup BufferedSplitDelivery BufferedFreeExit \
  BufferedPacketFrame BufferedFastFrame BufferedRestart BufferedChildDirect \
  BufferedChildAdmission BufferedGetRun BufferedFast BufferedSplitReturn \
  BufferedReceipt BufferedFreeReturn BufferedFreeCall BufferedChildPacket \
  BufferedGetterRow BufferedBegin BufferedRedirect BufferedCompiled \
  BufferedThunk BufferedPacket BufferedFreeSegment BufferedBridge \
  BufferedFree BufferedNamed BufferedChildren BufferedComplete \
  BufferedLabel JointLabel MainInstance BufferedControl \
  PlainHandles StackCompatibility SlotControl \
  HeapCheck Physical StartWalk CallerChain CallerRoots EntryPacket EntryFinite \
  EntryInventory EntryMetadata EntryCore EntryHeap EntryShadow EntrySpace \
  GetterRelocProbe FrozenCold ColdProvider ColdPublication ColdContents ColdCut ColdExclusive \
  ColdPermission ColdAliases ColdAddress ColdAtomic ColdWalk ColdLinked ColdProduce ColdTable ColdMemory ColdMemoryControl \
  ColdReply ColdReplyFixed ColdReplyThunk ColdReplyExample \
  ColdGetter ColdRequest ColdJoint \
  ColdAlternative ColdLocks ColdDispatch ColdCarry ColdPolicy \
  ColdEntry ColdEntryHistory ColdHistory ColdPublic ColdChosen ColdSafety ColdOverlap \
  ColdScan ColdEntryLoader \
  ColdResume ColdReceipt ColdOffer ColdConverted ColdConvertedRows ColdCrossing ColdHandlers ColdRows \
  ColdGetterVisit ColdFixedGetter ColdFixedHistory ColdFixedRoots ColdFixedRun ColdOrdinaryGetter \
  ColdBufferedGetter ColdBuffered ColdAdapterGetter ColdAdapterCases \
  ColdRestart ColdDirect ColdBuffer ColdAdapter ColdSelect \
  ColdLoan ColdLoanLimit ColdLoanControl ColdLockLoan ColdLockLimit \
  ColdCursor \
  EntryOpaque OpaqueControl \
  OutsideEntry OpaqueService OpaqueIdentity ServiceRequest \
  OpaqueMachine OpaqueRoute OpaqueLines OpaquePayload OpaqueSite OpaqueLoader \
  ReplayWitness ServiceLink ServiceOld ServiceRows ServiceReplay ServiceBoundary \
  ServiceReply ServiceReplyControl ServiceRefusal \
  ServiceControl ServiceReplayControl ServiceBoundaryControl ServiceDelivery ServiceDeliveryControl \
  ServiceTyped ServiceReach ServiceProducer ServiceProducerControl ServiceTypedControl \
  ServiceCut ServiceFree ServiceCutReach ServiceConsumer \
  EntryBridge EntryLoader EntryChecked EntryDecision EntryLinked EntryStorage EntryServices EntryRuntime \
  EntryBacking EntrySeparation CheckedStart \
  LocalCollect LocalFixedRow LocalFrame LocalLanding LocalLinks LocalOlder \
  LocalPacket LocalPacketEnter LocalPromotion LocalProtect LocalReceipt LocalSave \
  LocalStart LocalLive LocalNamedPath LocalBody LocalTransmit LocalRoute \
  LocalNamedPrefix LocalRun LocalItem LocalBridge LocalRows LocalSafety \
  LocalReady LocalSupply LocalStartup LocalFull PointerItem ProviderPacket MixedCalls PacketResult \
  CallerFast CallerInputs PointerCut PointerOffer CallerHit CallerPending CallerRestore \
  PointerClass CallerMatch IndirectSize IndirectTail IndirectCopy IndirectResume \
  OutsideRestore CallerBack RemoteMiss CallerDest PacketOffer PointerShort CallerMiss CallerFixed \
  CallerSetup RemoteSite CallerTag CallerBoth OutsidePaid OutsideBack Answer OutsideRun OutsideInvoke \
  OutsideFixed CallerOutside OpaqueDisplaced CallerReject PointerLocal CallerBranches CallerCursor \
  LocalInvoke LocalHit LocalPrologue LocalShort LocalMismatchRoute \
  LocalMismatchJump LocalMismatch LocalMissTarget LocalOnlyJump LocalOnlyShort \
  LocalPromoted LocalMiss PointerFixedJoin PacketLoads PacketReject \
  PacketPointerBridge PacketPointerSegment PacketPointerRows PacketSave PacketPrefix \
  PacketSetup PacketFreeReplay PacketGeneric PacketStable PacketProtect PacketAdmit \
  PacketPending PacketFastBack PacketMatch PacketGenericBack PacketFixed PacketSlow \
  PacketSendFast PacketCrossInputs PacketBoth PacketAtCall PacketCross \
  PacketOutsideBack PacketOutsideFixed PacketOutsideRun PacketOutside \
  ColdOutsideInvoke ColdOutsideBack ColdPacketOutsideBack ColdOutsideFixed ColdPacketOutsideFixed \
  OutsideService PacketOutsideService OutsideBridge OutsideEvidence OutsideDispatch OutsideSelected OutsideCheck OutsideFastControl OutsideEvidenceControl \
  PacketLocalInvoke PacketLocalHit PacketLocalTarget PacketLocalSetup PacketLocalOnlyJump \
  PacketLocalShort PacketLocalOnlyShort PacketLocalRead PacketLocalEntry PacketLocalPrologue \
  PacketLocalRoute PacketLocalJump PacketLocalLive PacketLocalArrive PacketLocalMismatch \
  PacketLocalProtect PacketLocalGuard PacketLocalReceipt PacketLocalPromoted PacketLocalMiss \
  PacketLocalJoin MixedImage IndirectStartup IndirectStartupControl MixedStart OutsideStartControl OutsideReturn SetjmpContract SetjmpLoop \
  SetjmpSites SetjmpReturn SetjmpSitesLoop \
  RemoteVariadic RemoteFixedRow RemoteActivation RemoteResume RemoteReceipt RemoteReplay RemoteEnd RemoteActual \
  ConvertedCut RemoteCell RemoteJoint RemoteCompatible RemoteCursor \
  ConvertedLive ConvertedExit RemoteSnapshot RemoteGrant RemoteAllocation RemoteStore RemotePoll ConvertedEdge RemoteBranch RemoteLoad RemoteOffset RemoteRows RemoteHistory RemoteOrigin RemoteConsumer \
  ConvertedLocal ConvertedInvoke ConvertedChild ConvertedReturn ConvertedResume \
  RemotePayload RemoteForward ConvertedScalar ConvertedBranch ConvertedGetter RemoteChild RemoteWide RemoteReturn RemoteExternal \
  RemoteThunkReturn RemoteThunk RemoteCompiled RemoteFree RemoteDispatch RemoteDispatchMiss \
  SetjmpExit SetjmpResult SetjmpExitLoop ResultRow ResultArea ResultExit ResultRun \
  SelectBuffer SelectBufferRun SelectBufferPreserve \
  SelectBufferLoad SelectBufferStore SelectBufferTyped \
  SelectBufferPop SelectBufferLeave SelectBufferWrapped SelectBufferRet SelectBufferExit \
  ResultCheck ResultCheckRun ResultFused ResultFusedRun \
  ServiceCopy ServiceBack ServiceCaller ServiceSetup ServiceGuard ServiceNext ServiceGuardControl ServiceDispatch ServiceBranch ServiceFirst ServicePrefix \
  ServiceScalar ServiceAccess ServiceImmediate ServiceStraight ServiceOrdinary \
  ServiceImageAccess ServiceImageJoin ServiceDriver ServiceWalk \
  ServiceCallerCuts ServiceFirstSite ServiceFirstLocals ServiceSiteAccess ServiceLinkedGuard ServiceInstall ServiceReturn \
  RemoteFixed RemoteSelect RemoteFixedSite SenderHistory PortableCrossing RemoteListing FixedSlots PortableStart PortableSafety RemoteFixedControl FixedSlotsControl RemoteShort RemoteTransfer \
  ColdOutsideProvider ColdPointerCut ColdPointerPass PointerEdge PointerMode ColdDynamic \
  SelectObligations ColdStartup ColdStartupControl SelectOrigin SelectChoice SelectChoiceItems \
  ColdImage ColdNamed FixedPolicy ColdFixedExternal ColdFastSupply \
  ColdRemoteExternal ColdNested \
  ColdPlan ColdSourcePlan ColdPlanScan ColdAgreement ColdShadow ColdPortable ColdStandard ColdPortableSafety ColdExtent \
  CallLocations CallLocationsControl CallNormalize DispatchLocations DispatchNormalize DispatchWindow ScalarSaved \
  ScalarHistory \
  ScalarInventory ScalarInventoryControl ScalarFrame ScalarFrameControl SelectResidual SelectDischarge \
  SelectJumpRead SelectJumpInput SelectPhiChecks SelectBufferInputs SelectBufferProtect SelectBufferTail \
  SelectBufferStep SelectSavedBuffer SelectSavedCell SelectSavedCall SelectSavedOpen SelectSavedBody SelectSavedMap SelectBufferCall SelectSavedSend \
  SelectSavedProgress SelectSavedSuspend SelectSavedChild SelectSavedFirst SelectSavedReturn SelectSavedStatus SelectBufferItems SelectBufferItemsRun \
  SelectDataChecks SelectValidExit SelectBranchChecks \
  SelectFusedChecks SelectCopyItems SelectPointerCopyItems SelectCompareItems SelectExtendItems SelectShiftItems \
  SelectLocalStructure SelectLocalBudget SelectEntryStructure \
  SelectAddressItems SelectItopItems SelectDivideItems SelectNegItems SelectSignItems SelectParityItems SelectTruncateItems \
  SelectGetterItems SelectGetterSymbols SelectGetterAlias SelectGetterSource SelectGetterConverse \
  SelectAllocItems SelectIntToFloatItems SelectFloatItems \
  SelectImagePrefix SelectImageMoves SelectImageHeader SelectImageOrdinary \
  SelectImageLoad SelectImageBank SelectImageExecution \
  SelectParameterHomes SelectParameterCount SelectOrdinaryInputs \
  SelectSlotInputs SelectSlotMoves SelectSlotGroup SelectSlotClear SelectEntrySlots \
  SelectParamWords SelectParamOwner SelectParamMove SelectParamGroup SelectParamImage SelectParameters SelectVariadicInputs \
  SelectPairChecks SelectPairEncoding SelectPairForms SelectBinaryForms SelectBinaryItems \
  SelectOffsetForms SelectAdjustItems SelectAccessItems SelectAccessOrigin SelectAccessInputs \
  SelectLoadItems SelectStoreItems SelectPointerItems SelectPointerStoreItems \
  SelectForwardItems SelectForwardSource SelectSpanItems SelectPlain SelectCursorItems SelectRetains \
  SelectForwardPipeline SelectSavedCopies SelectSavedLayout SelectSavedStep SelectSavedFrame LocatedCallResults SelectSavedDistinct SelectSavedResume \
  SelectSavedRoots SelectSavedWindow SelectSavedContinue SelectSavedEpilogue SelectSavedExit SelectSavedAdmission SelectSavedDriver SelectSavedPacket SelectSavedJoin \
  SelectConsumeSource SelectConsumeControl \
  SelectDirectTarget SelectDirectPlan SelectInvokeItems SelectInvokeSource SelectInvokeArguments \
  SelectInvokeDestination SelectInvokeImplementation SelectInvokeEntry SelectInvokeFamily \
  SelectDispatchItems SelectDispatchOperands SelectDispatchResult SelectDispatchLines SelectDispatchFamily \
  SelectPlainItems SelectPlainWide SelectPlainRest SelectValidated CertifiedStructure CertifiedImage \
  GetterChecks GetterSource GetterCopies GetterPromotion SelectGetterCandidate SelectGetterLink \
  WeakLines WeakMoves WeakAdapters WeakBlocks WeakFile WeakTarget \
  ImageResume AdapterListing JointStructure

REGS = OrderProof RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets \
  RegsLiveTotal RegsGenKill RegsLiveFixed RegsLivePaths RegsColorChoice RegsColorSafe \
  RegsCandidates RegsIntervalPoints RegsIntervalScan RegsColorCheck RegsIntervalBody \
  RegsIntervalEdges RegsIntervalBlock RegsIntervals RegsIntervalsCheck \
  RegsValidatorComplete RegsSupply OrderLaws OrderNames OrderOperations LivenessNames \
  LivenessTotal

PIZLONATE = PizlonatePollProof PizlonateEvidenceProof PizlonateProof PizlonateSoundness
CHECKS = HalfCheckProof CheckReuseProof CheckRenewProof CheckGuardProof CheckHoistProof ScheduleProof ChecksProof

# These definitions have no theorems for closed.sh.
PROOFS = $(REGS:=.vo) NfbProof.vo NfbTotal.vo $(PIZLONATE:=.vo) $(CHECKS:=.vo) $(AMD64:=.vo) \
  SelectOutside.vo SelectIndirectLink.vo PacketRoot.vo PacketBodyCut.vo ImageCold.vo NextRequest.vo Eligible.vo \
  PushPlan.vo DirectArms.vo GetterCut.vo JointInvariant.vo ReturnRows.vo SelectSignatures.vo JointLocalCalls.vo JointFamilies.vo PacketChild.vo RootGetCore.vo Catalog.vo PointerCatalog.vo \
  Frozen.vo ColdActual.vo LocalBridgeCases.vo PacketPointer.vo PacketLocalCases.vo PointerFrames.vo ColdNestedRows.vo

all: nanofil-backend RegsProof.vo SelectOutside.vo .regs-assumptions .pizlonate-assumptions .checks-assumptions .amd64-assumptions

# No Admitted and no axioms, in any backend file.
words:
	@if grep -nwE 'Admitted|Axiom|Axioms|Parameter|Conjecture' $(SOURCES); then \
	  echo "backend: no Admitted and no axioms" >&2; exit 1; fi

# Each process checks a batch of adjacent modules so that Rocq only
# has to read their shared imports once. Make starts a batch as soon
# as its proofs are ready and counts it against the normal job limit.
define closed
.$(1)-assumptions: .closed-$(firstword $(2))
.closed-$(firstword $(2)): words $(addsuffix .vo,$(wordlist 1,12,$(2)))
	@sh closed.sh '$$(basename $$(filter %.vo,$$^))' $$(FLAGS)
$(if $(word 13,$(2)),$(call closed,$(1),$(wordlist 13,$(words $(2)),$(2))))
endef

$(eval $(call closed,regs,$(REGS)))
$(eval $(call closed,pizlonate,$(PIZLONATE)))
# Each validator proof traverses a large part of the IR semantics.
# Give these checks separate jobs.
$(foreach m,$(CHECKS),$(eval $(call closed,checks,$(m))))
$(eval $(call closed,amd64,$(AMD64)))

.regs-assumptions .pizlonate-assumptions .checks-assumptions .amd64-assumptions:
	@touch $@

proofs: words $(PROOFS) .regs-assumptions .pizlonate-assumptions .checks-assumptions .amd64-assumptions

# What each file imports, the model's files included. rocq dep warns
# about the libraries of model files the backend does not import.
MODEL = $(shell find ../theories -name '*.v' | sort)

.deps: _RocqProject $(SOURCES) $(MODEL)
	rocq dep $(FLAGS) $(MODEL) $(SOURCES) >$@ 2>/dev/null

%.vo: %.v
	@start=$$(date +%s%N); rocq compile $(FLAGS) $< && \
	ms=$$((($$(date +%s%N) - start) / 1000000)) && \
	printf '@@nanofil-backend %4d.%01ds %5d lines %s\n' \
	  $$((ms / 1000)) $$((ms % 1000 / 100)) "$$(wc -l <$<)" $<

# Compiling Extract.v extracts; the driver is linked against it.
nanofil-backend: words Extract.vo extraction/audit.ml extraction/main.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -c nanofil_backend.mli nanofil_backend.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -open Nanofil_backend -c audit.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -linkpkg \
	  nanofil_backend.cmx audit.cmx main.ml -o ../nanofil-backend

clean:
	rm -f .deps .regs-assumptions .pizlonate-assumptions .checks-assumptions .amd64-assumptions *.vo *.vok *.vos *.glob .*.aux nanofil-backend
	rm -f extraction/nanofil_backend.ml extraction/nanofil_backend.mli extraction/*.cm* extraction/*.o

.PHONY: all words proofs clean

-include .deps
