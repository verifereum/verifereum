const mk_label = (hidecls) => {
  const label = document.createElement('label')
  const span = document.createElement('span')
  span.textContent = ` hide ${hidecls}`
  const selector = `tr:has(.${hidecls})`
  const checkbox = document.createElement('input')
  checkbox.type = 'checkbox'
  checkbox.addEventListener('change', (e) => {
    document.querySelectorAll(selector).forEach((tr) => {
      tr.classList.toggle('hide', e.currentTarget.checked)
    })
  })
  label.append(checkbox, span)
  return label
}

const div = document.createElement('div')
div.append(mk_label('passed'),
           mk_label('timeout'))

document.addEventListener('DOMContentLoaded', () =>
  document.querySelector('body').insertBefore(
    div, document.querySelector('table')))
