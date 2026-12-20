@echo off
rem Rebuild the independent-review package for the Featherweight Lean model:
rem   review\Review.lean            all Featherweight files merged, proofs replaced by sorry
rem   review\Featherweight_Spec.md  reviewer brief + rationale 27 + cited spec rules and rulings
rem   review\axioms.txt             #print axioms for the core theorems
rem Fails if the build, the stripped file's compile check or the axiom check fails.
python -I "%~dp0tools\make_review.py" %*
exit /b %errorlevel%
