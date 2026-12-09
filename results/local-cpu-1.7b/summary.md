# Results: qwen3-1.7b, kimina-prover-distill-1.7b

Kernel track, open-weight models via an OpenAI-compatible server, temperature 0.6, top-p 0.95, max 3072 output tokens, up to 1 attempts with grader feedback, 1 trial(s) per item, 8 items.

| Model | First try | With feedback | Real items, first try | Real items, with feedback | Calibration, with feedback | Verdict accuracy | Avg output tokens | Cost | $/solved |
|---|---|---|---|---|---|---|---|---|---|
| qwen3-1.7b | 0% (0/8) | 0% (0/8) | 0% (0/2) | 0% (0/2) | 0% (0/6) | - | 2975 | free | - |
| kimina-prover-distill-1.7b | 0% (0/8) | 0% (0/8) | 0% (0/2) | 0% (0/2) | 0% (0/6) | - | 2965 | free | - |

## Where attempts failed

`length` = ran out of output tokens; `format` = no usable Lean file; `lint`/`build`/`match`/`axioms`/`replay` = grader stages.

| Model | Attempts | Reached the compiler | length | format | lint | build | match | axioms | replay |
|---|---|---|---|---|---|---|---|---|---|
| qwen3-1.7b | 8 | 0% (0/8) | 7 | 1 | 0 | 0 | 0 | 0 | 0 |
| kimina-prover-distill-1.7b | 8 | 0% (0/8) | 7 | 1 | 0 | 0 | 0 | 0 | 0 |

## Per item (attempt that passed; `-` = not solved)

| Item | Calib | qwen3-1.7b | kimina-prover-distill-1.7b |
|---|---|---|---|
| P01 | yes | - | - |
| P02 | yes | - | - |
| P06 | yes | - | - |
| P07 | yes | - | - |
| P15 | yes | - | - |
| P21 | yes | - | - |
| P03 | no | - | - |
| P18 | no | - | - |
