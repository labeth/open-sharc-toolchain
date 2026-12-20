# model/

The engineering model of the toolchain (engineering-model-go): `engmod.yml` is the manifest,
`generate.sh` validates it and renders `generated/`.

Requirements are one document read from several files: `requirements.yml` (the existing ones)
and `requirements/*.yml`. Add new requirements in a file of their own under `requirements/`, one
per change or topic (for example `requirements/loop-hints.yml`, starting with `schemaVersion: 3`
and a `requirements:` list), not at the end of `requirements.yml`; edit an existing requirement
where it is. A requirement that realizes a published capability still needs its ID in the
`publications` list of `engmod.yml`.
