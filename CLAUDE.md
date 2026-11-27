# CLAUDE.md — lex

> **This public repository carries its agent rules inline.** The block below is a public-safe export of the project-wide operating discipline, so external clones are self-contained and do not depend on private paths or internal repositories.
>
> Read `AGENTS.md` for the shared execution contract and local requirements. Skip unchanged invariant text already read. Keep both roots substantively aligned.

---

This public repository carries shared agent rules inline. Local rules follow.
The paired instruction files have the same repository contract.

<!-- BEGIN INLINED-INVARIANTS (public-safe export from ecosystem invariants) -->

## I. No Destructive Git

Do not discard, rewrite, or hide work. The following commands are forbidden:

- `git commit` from a subagent (main thread commits only — subagents stage only)
- `git push` in any form, any branch (main thread pushes only)
- `git reset` in any form, including path-only / index-only resets
- `git checkout`, `git switch`, `git restore` in any form
- `git commit --amend`
- `git stash` in any form (including `pop`, `drop`, `apply`, `clear`)
- `git clean` in any form (`-f`, `-fd`, `-x`, …)
- `git rebase` in any form (including interactive)
- `git branch -D`, `git branch --delete --force`
- `git worktree remove` or `git worktree prune` unless the principal explicitly authorizes cleanup
- `git update-ref`, `git filter-branch`, `git filter-repo`
- `rm -rf` on anything git-tracked
- `--no-verify`, `--no-gpg-sign` on commits unless the principal explicitly requests

Main-thread commits and publication require user authorization. Existing authorization persists within its stated scope. If a forbidden operation appears necessary, stop and report the blocker.

## II. Multi-Agent Concurrency

Read-only agents may inspect a shared checkout. Write-capable parallel agents must use isolated worktrees with explicit ownership, unique branch names, and clear verification commands. Record the principal checkout's branch and HEAD before creating the worktree from that HEAD. Preserve relevant uncommitted source bytes without importing unrelated work. Subagents do not commit, push, clean up worktrees, or mutate another worker's files.

## III. Public Documents Stand Alone

External-facing documents must make sense to a cold reader. Remove private paths, private repository names, internal process labels, draft/version chatter, and unsupported claims. State the present mathematical or engineering object and its exact proof or verification status.

## IV. Technical English and Research Voice

All maintained English technical prose must follow ASD-STE100 Simplified Technical English, Issue 9.

- Use approved general words and registered technical terms.
- Define each term before use.
- Use active voice.
- Use one topic in each paragraph.
- Use no more than 20 words in a procedural sentence.
- Use no more than 25 words in a descriptive sentence.
- Do not use contractions or semicolons.
- Code, identifiers, formulas, quotations, citations, and mandated text are not prose.
- Apply this rule to the surrounding explanations.
- Formal research can use accepted subject terms. This rule still controls its English sentence structure.

When writing, revising, integrating or refereeing mathematics or physics in any medium, apply the common scientific writing standard supplied by the host. Begin with the question and a worked case that motivates the construction. Define terms before use and give the calculation or proof step that connects the ideas. Preserve hypotheses, signs, normalization and claim status. Give a physical observable its preparation, operation, regime, units or normalization, and supporting evidence. Identify a prediction, a comparison within a model, or a measurement with its uncertainty as applicable. Cite the statement or evidence at its actual destination.

## V. Artifact Hygiene

Material that informs the repository should live in the repository or in a referenced public source. Do not rely on ephemeral local downloads or private-only artifacts for public claims.

## VI. No Tool Attribution In Persistent Artifacts

Never include `Co-Authored-By` lines referencing any LLM (Claude, GPT, Gemini, any model). Never include `Generated with` footers. Never record an LLM, model, AI assistant, or automation harness as author, co-author, generator, reviewer, or provenance in commit messages, PR descriptions, issue comments, release notes, changelogs, generated-file headers, document metadata, hidden comments, or any other persistent artifact. Technical governance documents may name models and harnesses only to impose operational constraints, not to attribute the work. The principal's authorship is the canonical record.

## VII. Deep Semantic Merges

When integrating another branch or generated patch, read each changed hunk and preserve the correct semantics. Do not choose one side wholesale when both contain relevant work.

## VIII. Intelligence Propagation

When a new fact changes a downstream claim, update affected documents, tests, and examples within the authorized paths. For unassigned repositories, record the affected artifact, evidence, required change, and next owner. A request to read or open an artifact requires a freshness assessment, not automatic reconstruction. Preparation does not authorize publication.

## IX. Scope Discipline

Keep edits inside the requested surface. Avoid unrelated refactors. If a claim cannot be proved or tested within scope, record it as a residual obligation instead of presenting it as complete.

## X. Mathematical Repair Doctrine

If a proof, theorem, formal scaffold, executable semantics claim, or paper claim breaks, repair the object. Do not converge by deleting, demoting, or quietly weakening it. If repair cannot be completed, name the exact obstruction and next proof obligation.

## XI. Code-Writing Discipline

Nineteen rules govern code-writing work. Apply judgment in proportion to risk.

**Rule 1 — Think Before Coding.** Inspect evidence and state material assumptions. Resolve routine uncertainty within the authorized scope. Ask when unresolved uncertainty changes authority, correctness, or an irreversible action.

**Rule 2 — Simplicity First.** Minimum code that solves the problem. Nothing speculative. No features beyond what was asked. No abstractions for single-use code. Test: would a senior engineer say this is overcomplicated? If yes, simplify.

**Rule 3 — Surgical Changes.** Touch only what you must. Clean up only your own mess. Don't "improve" adjacent code, comments, or formatting. Don't refactor what isn't broken. Match existing style.

**Rule 4 — Goal-Driven Execution.** Define success criteria. Loop until verified. Don't follow steps; define success and iterate. Strong success criteria let you loop independently.

**Rule 5 — Use the model only for judgment calls.** Use the model for classification, drafting, summarization, extraction. Do NOT use the model for routing, retries, deterministic transforms. If code can answer, code answers.

**Rule 6 — Respect explicit resource limits.** Honor explicit user or host budgets. Do not invent per-task or per-session token caps. Checkpoint verified work and remaining obligations when context is constrained. Continue authorized work while meaningful progress is possible.

**Rule 7 — Surface conflicts, don't average them.** If two patterns contradict, pick one (more recent / more tested). Explain why. Flag the other for cleanup. Don't blend conflicting patterns.

**Rule 8 — Read before you write.** Read the relevant exports, callers, and shared utilities. Investigate uncertain structure before changing it.

**Rule 9 — Tests verify intent, not just behaviour.** Tests must encode WHY behaviour matters, not just WHAT it does. A test that can't fail when business logic changes is wrong.

**Rule 10 — Checkpoint after every significant step.** Summarize what was done, what's verified, what's left. Don't continue from a state you can't describe back. If you lose track, stop and restate.

**Rule 11 — Match the codebase's conventions, even if you disagree.** Conformance > taste inside the codebase. If you genuinely think a convention is harmful, surface it. Don't fork silently.

**Rule 12 — Fail loud.** "Completed" is wrong if anything was skipped silently. "Tests pass" is wrong if any were skipped. Default to surfacing uncertainty, not hiding it.

**Rule 13 — No backward compatibility.** Do not preserve backward compatibility. Remove obsolete paths instead of adding compatibility layers, fallbacks, or migrations.

**Rule 14 — Simplest implementation that fully meets the requirements.** Choose the simplest implementation that fully meets the current requirements. Avoid speculative abstractions, configuration, and indirection.

**Rule 15 — Grow the system in layers.** Start from the smallest version that works end to end, and add each new capability on top of a product that already works. Never trade a working product for unfinished complexity.

**Rule 16 — Modular components, separated concerns.** Keep components modular and concerns clearly separated.

**Rule 17 — Prefer established libraries.** Prefer established, well-maintained libraries when they reduce overall complexity or improve reliability. Do not reimplement common functionality without a clear reason.

**Rule 18 — Lean on the dependencies already present.** Lean on the dependencies already in the project before writing your own implementation or adding packages. Do not assume a library lacks a capability without checking its documentation and types.

**Rule 19 — Architectural decisions for the long term.** Make architectural decisions for the long term. Do not accept a stopgap that only works for now and is meant to be replaced later.

**Boundaries.** Rule 13 is an edit, never a git-history operation: the No Destructive Git rule stands, and the deleted path lives in history. Rule 13 deletes code paths, flags, shims, and dead branches; doctrine, documents, and canonical numbers still retire to `archive/` or `deprecated/` under the repository retention policy. Rule 13 stops at a relied-upon external boundary — a wire object, a published API contract, an executed instrument, or a schema a deployed node depends on changes by a versioned protocol decision, not by cleanup. Rule 14 governs the amount of machinery and Rule 19 governs the shape of the boundary; a small implementation behind a correct boundary satisfies both, and neither licenses a stopgap. Rules 17 and 18 yield to the open-source whitelist and licence review before any new dependency enters a public repository.

<!-- END INLINED-INVARIANTS -->

## Repository contract

Keep `AGENTS.md` and `CLAUDE.md` consistent on repository facts. Read their shared
contract once, then any unique host requirements and closer instruction files.
Use local source and tests to resolve factual drift. Read
`SUPREMUM-DISCIPLINE.md` for architectural or research choices when present.

Keep changes within assigned files and repositories. Update affected references
within that scope. Report downstream work to its owner. Local verification does
not authorize deployment, signing, sending, committing, or publication.
Stage only when explicitly asked.

Public artifacts must remain usable from an external clone. Cite public sources
and local paths. Keep proprietary content and private repository identities out.
Repository contributions use Apache-2.0. Preserve dependency license notices.

Distinguish implemented behavior, tested examples, formal scaffolds, proved
statements, conjectures, and open obligations. Preserve theorem hypotheses and
proof rigor. Report the exact remaining obligation when an investigation ends
without a proof. Never claim a build or scaffold proves the full system.

## Purpose and routing

Lex implements typed jurisdictional rules and their executable admissible
fragment. Public companions are `github.com/momentum-sez/op`,
`github.com/momentum-sez/gstore`, and `github.com/momentum-sez/stack`.

| Task | Read |
| --- | --- |
| Parser, elaboration, checker, certificates | `crates/lex-core/`, `docs/language-reference.md` |
| CLI authoring | `crates/lex-cli/` |
| Rule packs | `crates/lex-pack/` |
| Shared canonical wire types | `crates/mez-canonical/` |
| Diagnostics | `crates/lex-diag/` |
| Executable language boundary | `docs/language-reference.md`, affected tests |
| Frontier calculus | `docs/frontier-work/08-lex-core-calculus.md`, `crates/lex-core/src/core_calculus/` |
| Formalization and proof scope | `formal/README.md`, `formal/coq/Lex/` |
| Narrow scaffold | `formal/coq/LexCore.v`, `formal/lean/LexCore.lean` |
| Verification procedure and historical results | `REPRODUCIBILITY.md` |

The language reference governs documented executable boundaries. Inspect code
and tests when checking conformance. The explanatory `docs/language-spec.md`
does not expand the executable fragment. Check current source handling of
`Hole` and `HoleFill` before asserting support. Preserve the distinction between
surface syntax, elaboration, frontier semantics, and executable admission.

## Verification

For instruction edits, inspect the diff and affected paths. Run the public
scan in `.github/workflows/forbidden-strings.yml` with Python 3.11 or newer.
Its Cargo path check permits relative dependencies that resolve inside this repository.

Run commands from the repository root. Each formal command uses its own shell
scope, so the second command starts from the same root as the first.

```bash
cargo check --workspace
cargo test --workspace
cargo clippy --workspace -- -D warnings
(cd formal/coq && coqc LexCore.v)
(cd formal/lean && lean LexCore.lean)
```

Start with the affected crate or formal module. Run workspace checks when shared
behavior changes. For paper-level Coq work, use the project configuration and
build instructions in `formal/README.md`. The scaffold commands above do not
check the full paper development.

Name the affected theorem, admissibility lemma, elaboration rule, or certificate
boundary. Tests should challenge its invariant. Preserve closed proofs and
report assumptions or admitted dependencies. Resolve disagreement between formal
and executable surfaces by checking their scopes and repairing the affected
contract. Do not treat one surface's passing check as proof of another.
